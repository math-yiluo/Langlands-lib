import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.GlobalizationUniqueness
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Transport of a real derivative in a unitary matrix coefficient -/

set_option autoImplicit false

open Filter
open scoped InnerProductSpace Topology

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : HilbertRepresentation.{v, w} G}

private theorem inner_lieDerivativeFrechet_eq_neg (hπ : π.IsUnitary) (X : R.lieAlgebra)
    {x y : π.Space} (hx : x ∈ smoothVectorsFrechet R π.toFrechet)
    (hy : y ∈ smoothVectorsFrechet R π.toFrechet) :
    @inner ℂ π.Space _ y (lieDerivativeFrechet R π.toFrechet X x) =
      -@inner ℂ π.Space _ (lieDerivativeFrechet R π.toFrechet X y) x := by
  have dx := hasDerivAt_action_exp_smul π (hasLieDerivativeFrechet_of_mem hx X) 0
  have dy := hasDerivAt_action_exp_smul π (hasLieDerivativeFrechet_of_mem hy X) 0
  simp only [zero_smul, R.exp_zero, map_one] at dx dy
  have d := dy.inner ℂ dx
  have he : (fun t : ℝ => ⟪π.action (R.exp (t • X)) y, π.action (R.exp (t • X)) x⟫_ℂ) =
      fun _ => ⟪y, x⟫_ℂ := funext fun _ => hπ _ _ _
  rw [he, zero_smul, R.exp_zero, map_one, one_apply_eq_self, one_apply_eq_self] at d
  exact eq_neg_iff_add_eq_zero.mpr (d.unique (hasDerivAt_const _ _))

/-- In a unitary matrix coefficient, moving a real derivative across the group action
acts on its direction by the adjoint, and moving it to the test vector changes the sign.
In particular an adjoint eigenvalue of `a` gives a scalar factor in the coefficient at `m * a`. -/
theorem coefficient_harishChandraRealDerivative_eq_neg_of_adjoint_smul
    (hπ : π.IsUnitary) (m a : G) (X : R.lieAlgebra) (c : ℝ)
    (ha : R.adjoint a X = c • X) (x y : harishChandraSpace R π.toFrechet) :
    @inner ℂ π.Space _ y.val (π.action (m * a) (harishChandraRealDerivative R π.toFrechet X x).val) =
      -(c : ℂ) * @inner ℂ π.Space _ (harishChandraRealDerivative R π.toFrechet (R.adjoint m X) y).val
        (π.action (m * a) x.val) := by
  let g := m * a
  let z : π.Space := π.action g x.val
  let v : π.Space := y.val
  let dv : π.Space := (harishChandraRealDerivative R π.toFrechet (R.adjoint m X) y).val
  have hx : x.val ∈ smoothVectorsFrechet R π.toFrechet := x.property.2
  have hv : v ∈ smoothVectorsFrechet R π.toFrechet := y.property.2
  have hadj : R.adjoint g X = c • R.adjoint m X := by
    change R.adjoint (m * a) X = _
    rw [map_mul, LinearEquiv.mul_apply, ha, map_smul]
  calc
    _ = @inner ℂ π.Space _ v (lieDerivativeFrechet R π.toFrechet (R.adjoint g X) z) :=
      congrArg (@inner ℂ π.Space _ v) (action_lieDerivativeFrechet g hx X)
    _ = -@inner ℂ π.Space _ (lieDerivativeFrechet R π.toFrechet (R.adjoint g X) v) z :=
      inner_lieDerivativeFrechet_eq_neg hπ _ (action_mem_smoothVectorsFrechet g hx) hv
    _ = -⟪(c : ℂ) • dv, z⟫_ℂ := by
      apply congrArg (fun w : π.Space => -⟪w, z⟫_ℂ)
      exact (congrArg (fun Y => lieDerivativeFrechet R π.toFrechet Y v) hadj).trans
        (lieDerivativeFrechet_smul_left hv c (R.adjoint m X))
    _ = _ := by rw [inner_smul_left, Complex.conj_ofReal, neg_mul]

section Adjoint

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : IsTopologicalRing (R.lieAlgebra →L[ℝ] R.lieAlgebra) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := ↥R.lieAlgebra)).toNonUnitalSeminormedRing

/-- Along the one-parameter subgroup of `H`, the adjoint scales a real eigenvector of
`ad H` by the exponential of its eigenvalue times the parameter. -/
theorem adjoint_exp_smul_of_lie_eq_smul {H X : R.lieAlgebra} {r : ℝ}
    (hX : ⁅H, X⁆ = r • X) (t : ℝ) :
    R.adjoint (R.exp (t • H)) X = Real.exp (t * r) • X := by
  let D := R.continuousAd (t • H)
  have hD : D X = (t * r) • X := by
    rw [RealReductiveGroup.continuousAd_apply, smul_lie, hX, smul_smul]
  have hpow (n : ℕ) : (D ^ n) X = (t * r) ^ n • X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hD, smul_smul, pow_succ]
  let L := ContinuousLinearMap.apply ℝ R.lieAlgebra X
  let S := (ContinuousLinearMap.id ℝ ℝ).smulRight X
  rw [R.adjoint_exp_apply]
  change L (NormedSpace.exp D) = S (Real.exp (t * r))
  simp only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  rw [L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) D),
    S.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t * r))]
  apply tsum_congr
  intro n
  rw [L.map_smul]
  change ((n.factorial : ℝ)⁻¹) • (D ^ n) X =
    (((n.factorial : ℝ)⁻¹) * (t * r) ^ n) • X
  rw [hpow, smul_smul]

end Adjoint

/-- A derivative in a contracting adjoint eigendirection introduces the factor
`-exp (-α * t)` along `m * exp (t • H)`. -/
theorem coefficient_harishChandraRealDerivative_on_contracting_ray
    (hπ : π.IsUnitary) (m : G) {H X : R.lieAlgebra} {α : ℝ} (hX : ⁅H, X⁆ = -α • X)
    (x y : harishChandraSpace R π.toFrechet) (t : ℝ) :
    @inner ℂ π.Space _ y.val
      (π.action (m * R.exp (t • H)) (harishChandraRealDerivative R π.toFrechet X x).val) =
      -(Real.exp (-α * t) : ℂ) *
        @inner ℂ π.Space _ (harishChandraRealDerivative R π.toFrechet (R.adjoint m X) y).val
          (π.action (m * R.exp (t • H)) x.val) := by
  exact coefficient_harishChandraRealDerivative_eq_neg_of_adjoint_smul hπ m _ X _
    (by simpa only [mul_comm t (-α)] using adjoint_exp_smul_of_lie_eq_smul hX t) x y

/-- A bound by a power times `exp (β * t)` on the normalized coefficient with derivative
on the test vector implies decay for the derivative on the source vector when `β < α`. -/
def UnitaryCoefficientDecayOnContractingRay (m : G) (H X : R.lieAlgebra) (α β : ℝ)
    (x y : harishChandraSpace R π.toFrechet) (s : ℝ → ℂ) (C q : ℝ) : Prop :=
    π.IsUnitary → ⁅H, X⁆ = -α • X → β < α → (∀ᶠ t in atTop,
      ‖s t * @inner ℂ π.Space _ (harishChandraRealDerivative R π.toFrechet (R.adjoint m X) y).val
        (π.action (m * R.exp (t • H)) x.val)‖ ≤ C * (t ^ q * Real.exp (β * t))) →
    Tendsto (fun t : ℝ => s t * @inner ℂ π.Space _ y.val
      (π.action (m * R.exp (t • H)) (harishChandraRealDerivative R π.toFrechet X x).val))
      atTop (𝓝 0)

/-- Any normalization under which the coefficient with derivative on the test vector grows
at most like a power times `exp (β * t)`, with `β < α`, sends the differentiated source
coefficient to zero along the contracting ray. -/
theorem tendsto_normalized_coefficient_harishChandraRealDerivative_on_contracting_ray
    (m : G) (H X : R.lieAlgebra) (α β : ℝ) (x y : harishChandraSpace R π.toFrechet)
    (s : ℝ → ℂ) (C q : ℝ) :
    UnitaryCoefficientDecayOnContractingRay m H X α β x y s C q := by
  intro hπ hX hβα hbound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => C * (t ^ q * Real.exp (-(α - β) * t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q (α - β) (sub_pos.mpr hβα)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hbound] with t ht
  rw [coefficient_harishChandraRealDerivative_on_contracting_ray hπ m hX,
    mul_left_comm (s t), norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans_eq ?_
  have he : Real.exp (-α * t) * Real.exp (β * t) = Real.exp (-(α - β) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he]
  ring

end Langlands.RealReductive
