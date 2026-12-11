import Mathlib

def wishpool_target_prop : Prop :=
  ∃ weights : ℕ → ℝ,
    weights 0 = 1 ∧
    (∀ n : ℕ,
      HasSum
        (fun m : {m : Fin (n + 1) → ℕ // 0 < m (Fin.last n)} =>
          1 / Finset.prod Finset.univ
            (fun j : Fin (n + 1) => (Nat.nth Nat.Prime j.val : ℝ) ^ m.val j))
        (weights (n + 1))) ∧
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * weights n) Filter.atTop
      (nhds (Real.exp Real.eulerMascheroniConstant))
