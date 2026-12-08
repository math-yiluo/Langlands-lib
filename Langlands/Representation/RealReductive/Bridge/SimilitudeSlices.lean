import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact

/-!
# The norm-one slice of a real similitude group

The group `⁰G` of the linear real reductive realization of a similitude group is the
subgroup on which the square of the multiplier is one. The Cartan decomposition supplies
a compact factor and the exponential of a self-adjoint tangent. On the latter factor the
Cartan involution is both inversion and conjugation by the image of the imaginary unit.
-/

noncomputable section

open scoped TensorProduct Langlands.RealReductive
open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.LinearLieGroup
open MeasureTheory

namespace Langlands.RealReductive.Bridge

universe w

section Compact

variable {B G : Type*} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B] [TopologicalSpace B]
  [IsModuleTopology ℝ B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem compact_le_zeroGroup (R : RealReductiveGroup B G) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) : K ≤ R.zeroGroup := by
  intro g hg
  apply R.mem_zeroGroup_iff_abs.mpr
  intro χ hχ
  have hc : Continuous fun x => |(χ x : ℝ)| := (Units.continuous_val.comp hχ).abs
  exact eq_one_of_pos_of_zpow_mem (abs_pos.mpr (χ g).ne_zero) (hK.image hc)
    (fun n => ⟨g ^ n, K.pow_mem hg n, by
      change |(χ (g ^ n) : ℝ)| = _
      rw [map_pow, Units.val_pow_eq_pow_val, abs_pow]⟩)
    (fun n => ⟨g⁻¹ ^ n, K.pow_mem (K.inv_mem hg) n, by
      change |(χ (g⁻¹ ^ n) : ℝ)| = _
      rw [map_pow, map_inv, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        abs_pow, abs_inv]⟩)

end Compact

section Similitude

variable {A : Type w} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A) (h : AlgebraInvolution.PositiveComplexHom (σ.baseChange ℝ))

local notation "Rσ" => similitudeReal σ h

private def imaginaryUnitPoint : σ.Points ℝ :=
  ⟨(⟨h.val.hom Complex.I, h.val.hom (-Complex.I),
      h.val.hom_I_mul_hom_neg_I, h.val.hom_neg_I_mul_hom_I⟩, 1),
    ((σ.baseChange ℝ).mem_similitudes_iff _).mpr (by
      change h.val.hom Complex.I * σ.baseChange ℝ (h.val.hom Complex.I) = algebraMap ℝ _ 1
      rw [h.val.star_compatible, Complex.star_def, Complex.conj_I,
        h.val.hom_I_mul_hom_neg_I, map_one])⟩

private theorem cartan_eq_conjugation_of_multiplier_one (g : σ.Points ℝ)
    (hg : multiplier σ g = 1) :
    (Rσ).cartan g = (imaginaryUnitPoint σ h)⁻¹ * g * imaginaryUnitPoint σ h := by
  apply Subtype.ext
  refine Prod.ext (Units.ext ?_) ?_
  · rw [similitudeReal_cartan_fst_eq_smul]
    change (↑(multiplier σ g) : ℝ)⁻¹ • _ = _
    rw [hg, Units.val_one, inv_one, one_smul]
    rfl
  · rw [similitudeReal_cartan_snd]
    change (multiplier σ g)⁻¹ = 1⁻¹ * multiplier σ g * 1
    rw [hg]
    simp

private theorem cartan_exp_eq_inv (X : (Rσ).pSpace) :
    (Rσ).cartan ((Rσ).exp (X : (Rσ).lieAlgebra)) =
      ((Rσ).exp (X : (Rσ).lieAlgebra))⁻¹ := by
  let R := Rσ
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  have := moduleNormedRing_completeSpace (SimilitudeAmbient A)
  apply R.isEmbedding.injective
  rw [R.toUnits_cartan, R.cartanUnits_apply, map_inv, inv_inj]
  apply Units.ext
  rw [AlgebraInvolution.units_val, R.coe_toUnits_exp, involution_apply_exp,
    R.mem_pSpace.mp X.property]

/-- Every continuous real multiplicative character has square one on the norm-one group. -/
theorem normOne_le_zeroGroup : normOne σ ≤ (Rσ).zeroGroup := by
  let R := Rσ
  change normOne σ ≤ R.zeroGroup
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  have := moduleNormedRing_completeSpace (SimilitudeAmbient A)
  have hk : R.maximalCompact ≤ R.zeroGroup :=
    compact_le_zeroGroup R R.maximalCompact R.isCompact_maximalCompact
  intro g hg
  obtain ⟨e, he⟩ := (cartanDecomposition (SimilitudeAmbient A) (σ.Points ℝ) R).1
  obtain ⟨⟨k, X⟩, hkg⟩ := e.surjective g
  let p := R.exp (X : R.lieAlgebra)
  have hkp : (k : σ.Points ℝ) * p = g := by
    simpa only [he, R.cartanMap_apply, p] using hkg
  have hp : p ∈ normOne σ := by
    have hfactor : p = (k : σ.Points ℝ)⁻¹ * g := by rw [← hkp, inv_mul_cancel_left]
    rw [hfactor]
    exact (normOne σ).mul_mem
      ((normOne σ).inv_mem (zeroGroup_le_normOne σ h (hk k.property))) hg
  have hpν : multiplier σ p = 1 := by
    have hsquare : p = R.exp ((2 : ℝ)⁻¹ • (X : R.lieAlgebra)) ^ 2 := by
      rw [pow_two, ← R.exp_add_of_commute (Commute.refl _), ← add_smul]
      norm_num [p]
    have hnonneg : 0 ≤ (multiplier σ p : ℝ) := by
      rw [hsquare, map_pow, Units.val_pow_eq_pow_val]
      exact sq_nonneg _
    have hs : (multiplier σ p : ℝ) ^ 2 = 1 := by
      exact congrArg Units.val (show multiplier σ p ^ 2 = 1 from hp)
    apply Units.ext
    rcases sq_eq_one_iff.mp hs with hpos | hneg
    · exact hpos
    · linarith
  rw [← hkp]
  refine R.zeroGroup.mul_mem (hk k.property) ?_
  apply R.mem_zeroGroup.mpr
  intro χ _
  have hχ : χ (R.cartan p) = χ p := by
    rw [cartan_eq_conjugation_of_multiplier_one σ h p hpν, map_mul, map_mul, map_inv]
    simp [mul_comm, mul_left_comm]
  calc
    χ p ^ 2 = χ (R.cartan p) * χ p := by rw [hχ, pow_two]
    _ = 1 := by rw [cartan_exp_eq_inv σ h X, map_inv, inv_mul_cancel]

/-- The `⁰G` subgroup equals the Harris norm-one slice, with both multiplier signs. -/
theorem zeroGroup_eq_normOne : (Rσ).zeroGroup = normOne σ :=
  le_antisymm (zeroGroup_le_normOne σ h) (normOne_le_zeroGroup σ h)

/-- Identify the two slices by the identity on the underlying similitude points. -/
def normOneZeroGroupEquiv : normOne σ ≃ₜ* (Rσ).zeroGroup where
  toMulEquiv := MulEquiv.subgroupCongr (zeroGroup_eq_normOne σ h).symm
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

@[simp] theorem normOneZeroGroupEquiv_coe (g : normOne σ) :
    ((normOneZeroGroupEquiv σ h g : (Rσ).zeroGroup) : σ.Points ℝ) = g :=
  rfl

@[simp] theorem normOneZeroGroupEquiv_symm_coe (g : (Rσ).zeroGroup) :
    (((normOneZeroGroupEquiv σ h).symm g : normOne σ) : σ.Points ℝ) = g :=
  rfl

/-- Pushforward gives Haar measure on `⁰G` with the same scale. -/
theorem isHaarMeasure_map_normOneZeroGroupEquiv (μ : Measure (normOne σ))
    [μ.IsHaarMeasure] : (Measure.map (normOneZeroGroupEquiv σ h) μ).IsHaarMeasure :=
  (normOneZeroGroupEquiv σ h).isHaarMeasure_map μ

/-- The integrated trace is unchanged when the measure is transported from the norm-one group
to `⁰G`, since the integrated bounded operator is unchanged on each vector. -/
theorem hasTraceOn_map_normOneZeroGroupEquiv_iff
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : σ.Points ℝ →* (V →L[ℂ] V)) (μ : Measure (normOne σ)) (f : σ.Points ℝ → ℂ) (c : ℂ) :
    HasTraceOn π (Rσ).zeroGroup (Measure.map (normOneZeroGroupEquiv σ h) μ) f c ↔
      HasTraceOn π (normOne σ) μ f c := by
  let e := (normOneZeroGroupEquiv σ h).toHomeomorph.toMeasurableEquiv
  unfold HasTraceOn HasIntegratedOperator
  refine exists_congr fun T => and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => ?_))
  let F : (Rσ).zeroGroup → V := fun g => f g • π g x
  change (Integrable F (Measure.map e μ) ∧ T x = ∫ g, F g ∂(Measure.map e μ)) ↔
    (Integrable (F ∘ e) μ ∧ T x = ∫ g, (F ∘ e) g ∂μ)
  rw [integrable_map_equiv e F, integral_map_equiv e F]
  rfl

end Similitude

end Langlands.RealReductive.Bridge
