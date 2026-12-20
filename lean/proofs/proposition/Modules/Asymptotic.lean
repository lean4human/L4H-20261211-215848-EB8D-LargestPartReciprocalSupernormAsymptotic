import Geometric
open scoped BigOperators
open Filter Topology Real
namespace LagariasLargest
noncomputable section

def primeProduct (x : ℝ) : ℝ :=
    (∏ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1-(1:ℝ)/p))⁻¹

lemma product_eq (n : ℕ) :
    ∏ i : Fin (n+1), (1-primeQ i.val)⁻¹ = primeProduct (Nat.nth Nat.Prime n) := by
  classical
  unfold primeProduct
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_bij (fun i _ => Nat.nth Nat.Prime i.val) ?_ ?_ ?_ ?_
  · intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨(Nat.prime_nth_prime _).pos,?_⟩,Nat.prime_nth_prime _⟩
    rw [Nat.floor_natCast]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  · intro i hi j hj he
    exact Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he)
  · intro p hp
    obtain ⟨hp,hprime⟩ := Finset.mem_filter.mp hp
    have hle := (Finset.mem_Ioc.mp hp).2
    rw [Nat.floor_natCast] at hle
    have he : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := Nat.nth_count hprime
    have hi : Nat.primeCounting' p ≤ n := by
      apply (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp
      rw [he]
      exact hle
    exact ⟨⟨Nat.primeCounting' p,by omega⟩,Finset.mem_univ _,he⟩
  · intro i hi
    simp [primeQ,one_div]

lemma nth_top : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

lemma ratio (hm : Tendsto (fun x : ℝ => primeProduct x / log x) atTop (𝓝 (exp eulerMascheroniConstant)))
    (hp : Tendsto (fun x : ℝ => log x * (Nat.primeCounting ⌊x⌋₊ : ℝ) / x) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n:ℝ)*weights n) atTop (𝓝 (exp eulerMascheroniConstant)) := by
  have h1 := hm.comp nth_top
  have h2 := hp.comp nth_top
  have h3 := h1.mul h2
  simp only [mul_one] at h3
  have h4 : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)*weights (n+1)) atTop (𝓝 (exp eulerMascheroniConstant)) := by
    apply h3.congr
    intro n
    change (primeProduct (Nat.nth Nat.Prime n) / log (Nat.nth Nat.Prime n)) *
      (log (Nat.nth Nat.Prime n) * (Nat.primeCounting ⌊(Nat.nth Nat.Prime n:ℝ)⌋₊ : ℝ) / (Nat.nth Nat.Prime n)) = _
    rw [Nat.floor_natCast]
    have hcount : Nat.primeCounting (Nat.nth Nat.Prime n) = n+1 := by
      change Nat.count Nat.Prime (Nat.nth Nat.Prime n+1) = n+1
      exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
    rw [hcount,← product_eq]
    simp only [weights,primeQ]
    have hl : log (Nat.nth Nat.Prime n : ℝ) ≠ 0 :=
      (log_pos (by exact_mod_cast (Nat.prime_nth_prime n).one_lt)).ne'
    field_simp [hl]
  exact (tendsto_add_atTop_iff_nat 1).mp h4

end
end LagariasLargest
