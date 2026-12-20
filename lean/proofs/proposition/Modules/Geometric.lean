import Target

open scoped BigOperators
open Filter Topology
namespace LagariasLargest
noncomputable section

def primeQ (j : ℕ) : ℝ := (Nat.nth Nat.Prime j : ℝ)⁻¹

lemma q_nonneg (j : ℕ) : 0 ≤ primeQ j := by unfold primeQ; positivity
lemma q_lt_one (j : ℕ) : primeQ j < 1 := by
  unfold primeQ
  apply inv_lt_one_of_one_lt₀
  exact_mod_cast (Nat.prime_nth_prime j).one_lt

lemma vector_hasSum (n : ℕ) :
    HasSum (fun a : Fin n → ℕ => ∏ i : Fin n, primeQ i.val ^ a i)
      (∏ i : Fin n, (1-primeQ i.val)⁻¹) := by
  induction n with
  | zero =>
    have : Unique (Fin 0 → ℕ) := ⟨⟨fun i => i.elim0⟩,fun a => funext fun i => i.elim0⟩
    simp
  | succ n ih =>
    let e := Fin.snocEquiv (fun _ : Fin (n+1) => ℕ)
    have hlast := hasSum_geometric_of_lt_one (q_nonneg n) (q_lt_one n)
    have hs : Summable (fun a : ℕ × (Fin n → ℕ) => primeQ n ^ a.1 * ∏ i : Fin n, primeQ i.val ^ a.2 i) :=
      Summable.mul_of_nonneg (f := fun k : ℕ => primeQ n ^ k)
        (g := fun a : Fin n → ℕ => ∏ i : Fin n, primeQ i.val ^ a i) hlast.summable ih.summable
        (fun k => pow_nonneg (q_nonneg n) k)
        (fun a => Finset.prod_nonneg fun i _ => pow_nonneg (q_nonneg _) _)
    have hprod := hlast.mul ih hs
    rw [← e.hasSum_iff]
    convert hprod using 1
    · ext a
      change (∏ i : Fin (n+1), primeQ i.val ^ (e a) i) = _
      rw [Fin.prod_univ_castSucc]
      simp [e,Fin.snocEquiv,mul_comm]
    · rw [Fin.prod_univ_castSucc]
      simp [mul_comm]

end
end LagariasLargest

namespace LagariasLargest
noncomputable section

def addLast (n : ℕ) : (Fin (n+1) → ℕ) ≃
    {a : Fin (n+1) → ℕ // 0 < a (Fin.last n)} where
  toFun a := ⟨Fin.snoc (fun i => a i.castSucc) (a (Fin.last n)+1), by simp⟩
  invFun a := Fin.snoc (fun i => a.val i.castSucc) (a.val (Fin.last n)-1)
  left_inv a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv a := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
      omega
    · simp

def weights : ℕ → ℝ
  | 0 => 1
  | n+1 => primeQ n * ∏ i : Fin (n+1), (1-primeQ i.val)⁻¹

lemma weight_hasSum (n : ℕ) :
    HasSum (fun a : {a : Fin (n+1) → ℕ // 0 < a (Fin.last n)} =>
      1 / ∏ j : Fin (n+1), (Nat.nth Nat.Prime j.val : ℝ) ^ a.val j)
      (weights (n+1)) := by
  rw [← (addLast n).hasSum_iff]
  have h := (vector_hasSum (n+1)).mul_left (primeQ n)
  change HasSum _ (primeQ n * ∏ i : Fin (n+1), (1-primeQ i.val)⁻¹)
  convert h using 1
  ext a
  simp only [Function.comp_apply,one_div,← Finset.prod_inv_distrib,← inv_pow]
  change (∏ j : Fin (n+1), primeQ j.val ^ (addLast n a).val j) = _
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_castSucc]
  simp [addLast,pow_succ]
  ring

end
end LagariasLargest
