import Langlands.Representation.Archimedean.ModularIwasawaAveraging
import Langlands.Representation.RealReductive.InducedCompactPictureKernel
import Langlands.Representation.RealReductive.ParabolicInducingSliceHaar

/-! # Right covariance of the normalized induction kernel -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped CompactlySupported

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  [FiniteDimensional ℂ δ.Space]

private def inducingSliceToSubgroup : P.inducingSlice →* P.inducingSubgroup where
  toFun s := ⟨(s : R.zeroGroup), s.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- In the Haar measure of the inducing slice, the kernel integrand is a continuous
operator-valued function of a single slice variable. -/
def inducedCompactPictureKernelIntegrand (f : C_c(R.zeroGroup, ℂ))
    (k k' : R.maximalCompact) : C(P.inducingSlice, δ.Space →L[ℂ] δ.Space) := by
  let e (r : R.maximalCompact) : R.zeroGroup := R.maximalCompactZeroGroupEquiv r
  let t (s : P.inducingSlice) := e k * (s : R.zeroGroup) * (e k')⁻¹
  let q := P.inducingSliceToSubgroup
  let ρ := P.inducingRep δ ν
  have hq : Continuous q :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hρ : Continuous (fun p : P.inducingSubgroup × δ.Space => ρ p.1 p.2) :=
    P.continuous_inducingRep_apply δ ν
  have hδ : Continuous (ρ ∘ q) := by
    apply continuous_clm_apply.mpr
    intro a
    change Continuous ((fun p : P.inducingSubgroup × δ.Space => ρ p.1 p.2) ∘
      fun s => (q s, a))
    exact hρ.comp (hq.prodMk continuous_const)
  have ht : Continuous t := (continuous_const.mul continuous_subtype_val).mul continuous_const
  exact ⟨fun s => f (t s) • (ρ ∘ q) s, (f.continuous.comp ht).smul hδ⟩

private theorem hasCompactSupport_inducedCompactPictureKernelIntegrand
    (f : C_c(R.zeroGroup, ℂ)) (k k' : R.maximalCompact) :
    HasCompactSupport (P.inducedCompactPictureKernelIntegrand δ ν f k k') := by
  let e (r : R.maximalCompact) : R.zeroGroup := R.maximalCompactZeroGroupEquiv r
  let t (s : P.inducingSlice) := e k * (s : R.zeroGroup) * (e k')⁻¹
  have ht : IsClosedEmbedding t :=
    (Homeomorph.mulRight (e k')⁻¹).isClosedEmbedding.comp
      ((Homeomorph.mulLeft (e k)).isClosedEmbedding.comp P.isClosed_inducingSlice.isClosedEmbedding_subtypeVal)
  refine HasCompactSupport.intro (ht.isCompact_preimage f.hasCompactSupport) fun s hs => ?_
  have hzero : f (t s) = 0 := by
    by_contra hn
    exact hs (subset_tsupport f hn)
  change f (t s) • P.inducingRep δ ν (P.inducingSliceToSubgroup s) = 0
  rw [hzero, zero_smul]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μL : Measure P.leviSlice) [IsHaarMeasure μL]
  (μN : Measure P.nilradicalSubgroup) [IsHaarMeasure μN]

/-- The kernel in product coordinates is the integral against left Haar measure on the
inducing slice. -/
theorem inducedCompactPictureKernel_eq_integral_inducingSlice (f : C_c(R.zeroGroup, ℂ))
    (k k' : R.maximalCompact) :
    P.inducedCompactPictureKernel δ ν μL μN f (k, k') =
      ∫ s, P.inducedCompactPictureKernelIntegrand δ ν f k k' s ∂P.inducingSliceHaar μL μN := by
  let := R.secondCountableTopology_zeroGroup
  let := R.secondCountableTopology
  let : SecondCountableTopology P.leviSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.leviSlice : Set R.zeroGroup)
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have hF := (P.inducedCompactPictureKernelIntegrand δ ν f k k').continuous
    |>.stronglyMeasurable_of_hasCompactSupport
      (P.hasCompactSupport_inducedCompactPictureKernelIntegrand δ ν f k k')
  rw [P.inducedCompactPictureKernel_apply, inducingSliceHaar,
    integral_map P.inducingSliceHomeomorph.continuous.measurable.aemeasurable hF.aestronglyMeasurable]
  rfl

/-- Right translation of the second kernel variable by `m ∈ K ∩ M` composes the kernel
on the right with `δ(m)`. -/
theorem inducedCompactPictureKernel_mul_right (f : C_c(R.zeroGroup, ℂ))
    (k k' m : R.maximalCompact) (hm : (m : G) ∈ P.zeroLeviSubgroup) :
    P.inducedCompactPictureKernel δ ν μL μN f (k, k' * m) =
      (P.inducedCompactPictureKernel δ ν μL μN f (k, k')).comp (δ.action ⟨m, hm⟩) := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace P.inducingSlice := P.isClosed_inducingSlice.locallyCompactSpace
  let : SecondCountableTopology P.inducingSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (P.inducingSlice : Set R.zeroGroup)
  let e (r : R.maximalCompact) : R.zeroGroup := R.maximalCompactZeroGroupEquiv r
  let p : P.inducingSlice := ⟨e m, P.leviSubgroup_le_inducingSubgroup hm.1⟩
  let μP := P.inducingSliceHaar μL μN
  let : IsHaarMeasure μP := P.isHaarMeasure_inducingSliceHaar μL μN
  have hK : IsCompact (R.maximalCompact.subgroupOf R.zeroGroup : Set R.zeroGroup) :=
    R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage R.isCompact_maximalCompact
  have hp : (p : R.zeroGroup) ∈ R.maximalCompact.subgroupOf R.zeroGroup :=
    (R.maximalCompactZeroGroupEquiv m).property
  have hmod := Langlands.Archimedean.modularCharacter_eq_one_of_mem_compact_intersection
    P.isClosed_inducingSlice hK p hp
  have hmap : μP.map (· * p) = μP := by
    rw [map_right_mul_eq_modularCharacterFun_smul]
    change modularCharacter p • μP = μP
    rw [hmod, one_smul]
  let F (r : R.maximalCompact) := P.inducedCompactPictureKernelIntegrand δ ν f k r
  let C := (ContinuousLinearMap.compL ℂ δ.Space δ.Space δ.Space).flip (δ.action ⟨m, hm⟩)
  have hi : Integrable (F k') μP :=
    (F k').continuous.integrable_of_hasCompactSupport
      (P.hasCompactSupport_inducedCompactPictureKernelIntegrand δ ν f k k')
  have hshift : (∫ s, F (k' * m) s ∂μP) = ∫ s, F (k' * m) (s * p) ∂μP := by
    have hr : Continuous (fun s : P.inducingSlice => s * p) := continuous_id.mul continuous_const
    have h := integral_map (μ := μP) hr.measurable.aemeasurable
      ((F (k' * m)).continuous.aestronglyMeasurable (μ := μP.map (· * p)))
    rwa [hmap] at h
  have he : e (k' * m) = e k' * e m :=
    congrArg Subtype.val (map_mul R.maximalCompactZeroGroupEquiv k' m)
  have hδ : P.inducingRep δ ν (P.inducingSliceToSubgroup p) = δ.action ⟨m, hm⟩ :=
    P.inducingRep_of_mem δ ν (m := P.inducingSliceToSubgroup p) hm
  rw [P.inducedCompactPictureKernel_eq_integral_inducingSlice,
    P.inducedCompactPictureKernel_eq_integral_inducingSlice]
  calc
    (∫ s, F (k' * m) s ∂μP) = ∫ s, F (k' * m) (s * p) ∂μP := hshift
    _ = ∫ s, C (F k' s) ∂μP := by
      apply integral_congr_ae
      filter_upwards with s
      have harg : e k * ((s * p : P.inducingSlice) : R.zeroGroup) * (e (k' * m))⁻¹ =
          e k * (s : R.zeroGroup) * (e k')⁻¹ := by
        rw [Subgroup.coe_mul, he]
        change e k * ((s : R.zeroGroup) * e m) * (e k' * e m)⁻¹ = _
        group
      change f (e k * ((s * p : P.inducingSlice) : R.zeroGroup) * (e (k' * m))⁻¹) •
          P.inducingRep δ ν (P.inducingSliceToSubgroup (s * p)) =
        (f (e k * (s : R.zeroGroup) * (e k')⁻¹) •
          P.inducingRep δ ν (P.inducingSliceToSubgroup s)).comp (δ.action ⟨m, hm⟩)
      rw [harg, map_mul P.inducingSliceToSubgroup s p,
        map_mul (P.inducingRep δ ν) (P.inducingSliceToSubgroup s) (P.inducingSliceToSubgroup p),
        hδ]
      rfl
    _ = _ := C.integral_comp_comm hi

end Langlands.RealReductive.ParabolicPair
