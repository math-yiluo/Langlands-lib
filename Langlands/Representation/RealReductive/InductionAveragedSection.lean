import Langlands.Representation.RealReductive.ProperKernelSmoothing
import Langlands.Representation.RealReductive.HilbertSmoothIntegral
import Langlands.Representation.RealReductive.HilbertSmoothAction
import Langlands.Representation.RealReductive.LeviGroup

/-!
# Smooth vectors of the induced picture obtained by averaging over the inducing subgroup

For a bump function `φ` on `𝔸` with compact support in the units and a vector `v` of the
inducing representation, the average over the inducing subgroup `S = Z_G(A) N`
`F(g) = ∫_S φ(g s) (σ ⊗ e^{ν+ρ})(s) v ds` is a smooth vector of the induced picture.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter Set
open scoped ContDiff

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, b} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (μ : Measure P.inducingSubgroup) (φ : 𝔸 → ℝ) (v : σ.Space)

/-- The average `g ↦ ∫_S φ(g s) (σ ⊗ e^{ν+ρ})(s) v dμ(s)` over the inducing subgroup
`S = Z_G(A) N`, with `g s` viewed in `𝔸`. -/
def averagedSection (g : G) : σ.Space :=
  properKernelIntegral μ (fun g : G => (R.toUnits g : 𝔸)) (fun p : 𝔸 × 𝔸 => φ (p.1 * p.2))
    (Subtype.val : P.inducingSubgroup → G) (fun s => P.inducingRep σ ν s v) g

omit [BorelSpace G] in
theorem averagedSection_apply (g : G) : P.averagedSection σ ν μ φ v g =
    ∫ s, φ ((R.toUnits g : 𝔸) * (R.toUnits (s : G) : 𝔸)) • P.inducingRep σ ν s v ∂μ := rfl

section Hypotheses

variable {φ}

omit [MeasurableSpace G] [BorelSpace G] in
theorem isSmoothingKernel_averaged (hφ : ContDiff ℝ ∞ φ) (hφc : IsCompact (tsupport φ))
    (hφu : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸)) :
    IsSmoothingKernel (fun g : G => (R.toUnits g : 𝔸)) (fun p : 𝔸 × 𝔸 => φ (p.1 * p.2)) :=
  ⟨hφ.comp contDiff_mul, tsupport φ, isClosed_tsupport _,
    R.isCompact_preimage_coe_toUnits hφc hφu, fun _ hp => subset_tsupport _ hp⟩

omit [MeasurableSpace G] [BorelSpace G] in
theorem isCompact_preimage_inducingSubgroup {K : Set G} (hK : IsCompact K) :
    IsCompact ((Subtype.val : P.inducingSubgroup → G) ⁻¹' K) :=
  P.isClosed_inducingSubgroup.isClosedEmbedding_subtypeVal.isCompact_preimage hK

omit [MeasurableSpace G] [BorelSpace G] in
theorem toUnits_mul_coe (g h : G) :
    (R.toUnits (g * h) : 𝔸) = (R.toUnits g : 𝔸) * (R.toUnits h : 𝔸) := by rw [map_mul]; rfl

omit [MeasurableSpace G] [BorelSpace G] in
theorem continuous_coe_toUnits : Continuous fun g : G => (R.toUnits g : 𝔸) :=
  Units.continuous_val.comp R.isEmbedding.continuous

omit [MeasurableSpace G] [BorelSpace G] in
/-- The scalar factor `s ↦ e^{(ν+ρ)(H(s))}` of the inducing representation is continuous. -/
theorem continuous_inducingCoeff : Continuous fun s : P.inducingSubgroup =>
    Complex.exp (ν (P.splitCoord (P.inducingLevi s)) +
      (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)) := by
  have hH : Continuous fun s : P.inducingSubgroup => P.splitCoord (P.inducingLevi s) :=
    P.continuous_splitCoord.comp P.continuous_inducingLevi
  have hν : Continuous fun X : P.splitPart => ν X :=
    (ν : P.splitPart →ₗ[ℝ] ℂ).continuous_of_finiteDimensional
  have hρ : Continuous fun X : P.splitPart => (P.rho X : ℂ) :=
    Complex.continuous_ofReal.comp P.rho.continuous_of_finiteDimensional
  exact Complex.continuous_exp.comp ((hν.comp hH).add (hρ.comp hH))

omit [MeasurableSpace G] [BorelSpace G] in
theorem continuous_inducingRep_apply_const (w : σ.Space) :
    Continuous fun s : P.inducingSubgroup => P.inducingRep σ ν s w := by
  have hσ : Continuous fun s : P.inducingSubgroup =>
      σ.action (P.zeroLeviPart (P.inducingLevi s)) w :=
    σ.continuous_action.comp
      ((P.continuous_zeroLeviPart.comp P.continuous_inducingLevi).prodMk continuous_const)
  simp only [inducingRep_apply, _root_.smul_apply]
  exact (P.continuous_inducingCoeff ν).smul hσ

omit [MeasurableSpace G] [BorelSpace G] in
/-- For a smooth vector `w`, the orbit `s ↦ (σ ⊗ e^{ν+ρ})(s) w` lifts to a continuous family of
smooth vectors for the word topology. -/
theorem exists_continuous_smooth_family {w : σ.Space}
    (hw : w ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet) :
    ∃ γ : P.inducingSubgroup → HilbertSmooth P.zeroLevi σ, Continuous γ ∧
      ∀ s, P.inducingRep σ ν s w = HilbertSmooth.derivative P.zeroLevi σ [] (γ s) := by
  let x := (HilbertSmooth.toSmooth P.zeroLevi σ).symm ⟨w, hw⟩
  refine ⟨fun s => Complex.exp (ν (P.splitCoord (P.inducingLevi s)) +
      (P.rho (P.splitCoord (P.inducingLevi s)) : ℂ)) •
      HilbertSmooth.action P.zeroLevi σ (P.zeroLeviPart (P.inducingLevi s)) x, ?_, fun s => ?_⟩
  · exact (P.continuous_inducingCoeff ν).smul ((HilbertSmooth.continuous_action P.zeroLevi σ).comp
      ((P.continuous_zeroLeviPart.comp P.continuous_inducingLevi).prodMk continuous_const))
  · rw [map_smul, HilbertSmooth.derivative_nil_action, HilbertSmooth.derivative_nil]
    simp only [x, LinearEquiv.apply_symm_apply]
    rfl

variable [IsFiniteMeasureOnCompacts μ]

theorem integrable_averaged (hφ : ContDiff ℝ ∞ φ) (hφc : IsCompact (tsupport φ))
    (hφu : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : P.inducingSubgroup → E} (hf : Continuous f) (g : G) :
    Integrable (fun s : P.inducingSubgroup =>
      φ ((R.toUnits g : 𝔸) * (R.toUnits (s : G) : 𝔸)) • f s) μ := by
  have _ := R.secondCountableTopology
  have _ := R.t2Space
  have _ : SecondCountableTopology P.inducingSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.inducingSubgroup : Set G)
  exact (isSmoothingKernel_averaged (R := R) hφ hφc hφu).integrable_proper μ toUnits_mul_coe
    continuous_coe_toUnits continuous_subtype_val
    (fun _ hK => P.isCompact_preimage_inducingSubgroup hK) hf g

/-- The averaged section is covariant under the inducing subgroup. -/
theorem averagedSection_mul [μ.IsMulLeftInvariant] (hφ : ContDiff ℝ ∞ φ)
    (hφc : IsCompact (tsupport φ)) (hφu : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸))
    (g : G) (s' : P.inducingSubgroup) :
    P.averagedSection σ ν μ φ v (g * s') =
      P.inducingRep σ ν s'⁻¹ (P.averagedSection σ ν μ φ v g) := by
  set h : P.inducingSubgroup → σ.Space := fun s =>
    φ ((R.toUnits (g * s') : 𝔸) * (R.toUnits (s : G) : 𝔸)) • P.inducingRep σ ν s v with hh
  calc P.averagedSection σ ν μ φ v (g * s') = ∫ s, h s ∂μ := rfl
    _ = ∫ s, h (s'⁻¹ * s) ∂μ := (integral_mul_left_eq_self h s'⁻¹).symm
    _ = ∫ s, P.inducingRep σ ν s'⁻¹
          (φ ((R.toUnits g : 𝔸) * (R.toUnits (s : G) : 𝔸)) • P.inducingRep σ ν s v) ∂μ := by
        congr 1
        funext s
        simp only [hh, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Units.val_mul,
          mul_apply_eq_comp, ContinuousLinearMap.map_smul_of_tower]
        congr 2
        rw [mul_assoc, ← mul_assoc (R.toUnits (s' : G) : 𝔸), ← Units.val_mul, mul_inv_cancel,
          Units.val_one, one_mul]
    _ = P.inducingRep σ ν s'⁻¹ (P.averagedSection σ ν μ φ v g) :=
        (P.inducingRep σ ν s'⁻¹).integral_comp_comm
          (P.integrable_averaged μ hφ hφc hφu (P.continuous_inducingRep_apply_const σ ν v) g)

/-- The averaged section is smooth along the one-parameter subgroups. -/
theorem isSmoothAlong_averagedSection (hφ : ContDiff ℝ ∞ φ) (hφc : IsCompact (tsupport φ))
    (hφu : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸)) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) (P.averagedSection σ ν μ φ v) := by
  have _ := R.secondCountableTopology
  have _ := R.t2Space
  have _ := R.locallyCompactSpace
  have _ : SecondCountableTopology P.inducingSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.inducingSubgroup : Set G)
  have hγ : ∀ X : R.lieAlgebra, Continuous fun t : ℝ =>
      R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t) := fun X => by
    simp only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply]
    exact R.continuous_exp.comp (continuous_id.smul continuous_const)
  have hγx : ∀ (X : R.lieAlgebra) (t : ℝ),
      (R.toUnits (R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t)) : 𝔸) =
        NormedSpace.exp (t • (X : 𝔸)) := fun X t => by
    simp only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply,
      RealReductiveGroup.coe_toUnits_exp]
    rfl
  exact isSmoothAlong_properKernelIntegral μ toUnits_mul_coe continuous_coe_toUnits
    (isSmoothingKernel_averaged (R := R) hφ hφc hφu) continuous_subtype_val
    (fun _ hK => P.isCompact_preimage_inducingSubgroup hK)
    (P.continuous_inducingRep_apply_const σ ν v) _ (fun X => (X : 𝔸)) hγ hγx

/-- **The averaged section is a smooth vector of the induced picture.** -/
theorem averagedSection_mem [μ.IsMulLeftInvariant] (hφ : ContDiff ℝ ∞ φ)
    (hφc : IsCompact (tsupport φ)) (hφu : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸)) :
    P.averagedSection σ ν μ φ v ∈ P.normalizedInductionSmooth σ ν :=
  P.mem_normalizedInductionSmooth_of_covariant σ ν
    (P.isSmoothAlong_averagedSection σ ν μ v hφ hφc hφu)
    (P.averagedSection_mul σ ν μ v hφ hφc hφu)

omit [BorelSpace G] [IsFiniteMeasureOnCompacts μ] in
/-- The averaged section vanishes at `g` unless `g s` lies in the support of `φ` for some `s`
in the inducing subgroup. -/
theorem exists_of_averagedSection_ne_zero {g : G} (h : P.averagedSection σ ν μ φ v g ≠ 0) :
    ∃ s : P.inducingSubgroup, (R.toUnits (g * s) : 𝔸) ∈ tsupport φ := by
  by_contra hs
  push Not at hs
  apply h
  rw [averagedSection_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun s => ?_)
  have h0 : φ ((R.toUnits g : 𝔸) * (R.toUnits (s : G) : 𝔸)) = 0 := by
    rw [← toUnits_mul_coe]
    exact image_eq_zero_of_notMem_tsupport (hs s)
  simp [h0]

omit [MeasurableSpace G] [BorelSpace G] [IsFiniteMeasureOnCompacts μ] in
/-- The weight `s ↦ φ(g s)` on the inducing subgroup has compact support. -/
theorem hasCompactSupport_weight (hφc : IsCompact (tsupport φ))
    (hφu : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸)) (g : G) :
    HasCompactSupport fun s : P.inducingSubgroup =>
      φ ((R.toUnits g : 𝔸) * (R.toUnits (s : G) : 𝔸)) := by
  have _ := R.t2Space
  have hK := R.isCompact_preimage_coe_toUnits hφc hφu
  refine HasCompactSupport.intro (P.isCompact_preimage_inducingSubgroup
    ((Homeomorph.mulLeft g).isCompact_preimage.mpr hK)) fun s hs => ?_
  rw [← toUnits_mul_coe]
  exact image_eq_zero_of_notMem_tsupport hs

omit [MeasurableSpace G] [BorelSpace G] [IsFiniteMeasureOnCompacts μ] in
theorem continuous_weight (hφ : ContDiff ℝ ∞ φ) (g : G) :
    Continuous fun s : P.inducingSubgroup => φ ((R.toUnits g : 𝔸) * (R.toUnits (s : G) : 𝔸)) :=
  hφ.continuous.comp (continuous_const.mul (continuous_coe_toUnits.comp continuous_subtype_val))

/-- **A functional continuous on smooth vectors passes through the average** of a smooth
vector, for unitary `σ`. -/
theorem apply_averagedSection (hσ : σ.IsUnitary) (ℓ : Module.Dual ℂ σ.Space)
    (hℓ : IsContinuousOnSmoothVectorsFrechet P.zeroLevi σ.toFrechet
      (ℓ.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype))
    (hv : v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet) (hφ : ContDiff ℝ ∞ φ)
    (hφc : IsCompact (tsupport φ)) (hφu : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸))
    (g : G) : ℓ (P.averagedSection σ ν μ φ v g) =
      ∫ s, φ ((R.toUnits g : 𝔸) * (R.toUnits (s : G) : 𝔸)) • ℓ (P.inducingRep σ ν s v) ∂μ := by
  have _ := R.secondCountableTopology
  have _ : SecondCountableTopology P.inducingSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.inducingSubgroup : Set G)
  obtain ⟨γ, hγ, hγv⟩ := P.exists_continuous_smooth_family σ ν hv
  rw [averagedSection_apply]
  simp only [hγv]
  exact HilbertSmooth.integral_comm P.zeroLevi σ μ hσ ℓ hℓ hγ (P.continuous_weight hφ g)
    (P.hasCompactSupport_weight hφc hφu g)

omit [MeasurableSpace G] [BorelSpace G] [IsFiniteMeasureOnCompacts μ] in
/-- The matrix coefficient `s ↦ ℓ((σ ⊗ e^{ν+ρ})(s) v)` of a smooth vector is continuous. -/
theorem continuous_apply_inducingRep (ℓ : Module.Dual ℂ σ.Space)
    (hℓ : IsContinuousOnSmoothVectorsFrechet P.zeroLevi σ.toFrechet
      (ℓ.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype))
    (hv : v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet) :
    Continuous fun s : P.inducingSubgroup => ℓ (P.inducingRep σ ν s v) := by
  obtain ⟨γ, hγ, hγv⟩ := P.exists_continuous_smooth_family σ ν hv
  obtain ⟨T, l, hl⟩ := HilbertSmooth.exists_factor P.zeroLevi σ ℓ hℓ
  have hc := (HilbertSmooth.continuous_iff P.zeroLevi σ).mp hγ
  simp only [hγv, hl]
  exact l.continuous.comp (continuous_pi fun w => hc w.1)

/-- The function `g ↦ ℓ(F(g))` for the averaged section `F` is continuous. -/
theorem continuous_apply_averagedSection (hσ : σ.IsUnitary) (ℓ : Module.Dual ℂ σ.Space)
    (hℓ : IsContinuousOnSmoothVectorsFrechet P.zeroLevi σ.toFrechet
      (ℓ.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype))
    (hv : v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet) (hφ : ContDiff ℝ ∞ φ)
    (hφc : IsCompact (tsupport φ)) (hφu : tsupport φ ⊆ Set.range (Units.val : 𝔸ˣ → 𝔸)) :
    Continuous fun g => ℓ (P.averagedSection σ ν μ φ v g) := by
  have _ := R.secondCountableTopology
  have _ := R.t2Space
  have _ := R.locallyCompactSpace
  have _ : SecondCountableTopology P.inducingSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.inducingSubgroup : Set G)
  have h : (fun g => ℓ (P.averagedSection σ ν μ φ v g)) =
      properKernelIntegral μ (fun g : G => (R.toUnits g : 𝔸)) (fun p : 𝔸 × 𝔸 => φ (p.1 * p.2))
        (Subtype.val : P.inducingSubgroup → G) (fun s => ℓ (P.inducingRep σ ν s v)) := by
    funext g
    exact P.apply_averagedSection σ ν μ v hσ ℓ hℓ hv hφ hφc hφu g
  rw [h]
  exact continuous_properKernelIntegral μ toUnits_mul_coe continuous_coe_toUnits
    (isSmoothingKernel_averaged (R := R) hφ hφc hφu) continuous_subtype_val
    (fun _ hK => P.isCompact_preimage_inducingSubgroup hK)
    (P.continuous_apply_inducingRep σ ν v ℓ hℓ hv)

end Hypotheses

end Langlands.RealReductive.ParabolicPair
