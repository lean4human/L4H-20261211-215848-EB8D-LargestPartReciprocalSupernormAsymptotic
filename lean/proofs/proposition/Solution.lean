-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import Asymptotic
import D5.S3.Weil.Mertens.Third
import D5.S3.Arith.Robin.PriceRecord.PrimeBoundarySecondOrder

open scoped BigOperators
open Filter Topology Real
open LagariasLargest
open D5.S3.Arith.Robin.PriceRecord

lemma mertens_ratio :
    Tendsto (fun x : ℝ => primeProduct x / log x) atTop (𝓝 (exp eulerMascheroniConstant)) := by
  have hne : ∀ᶠ x : ℝ in atTop, (exp (-eulerMascheroniConstant) / log x)⁻¹ ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact inv_ne_zero (div_ne_zero (exp_ne_zero _) (log_pos hx).ne')
  have hraw := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Mertens.E₃.bound''.inv
  have h := hraw.mul_const (exp eulerMascheroniConstant)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  change (primeProduct x / (exp (-eulerMascheroniConstant) / log x)⁻¹) *
      exp eulerMascheroniConstant = primeProduct x / log x
  rw [exp_neg]
  field_simp [(log_pos hx).ne', exp_ne_zero eulerMascheroniConstant]

theorem wishpool_solution : wishpool_target_prop :=
  ⟨weights,rfl,weight_hasSum,ratio mertens_ratio PrimeBoundarySecondOrder.pi_normalized⟩
