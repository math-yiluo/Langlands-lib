import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.ParabolicInducingSlice
import Langlands.Representation.Unitary.CompactGroupFiniteType
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! # The finite-dimensional kernel in the compact picture of parabolic induction -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped CompactlySupported Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- Basic data with compact `M` have finite-dimensional inducing space. -/
theorem IsBasicData.finiteDimensional {P : ParabolicPair R}
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (h : P.IsBasicData δ ν) (hM : IsCompact (P.zeroLeviSubgroup : Set G)) :
    FiniteDimensional ℂ δ.Space := by
  let : CompactSpace P.zeroLeviSubgroup := isCompact_iff_compactSpace.mp hM
  let : MeasurableSpace P.zeroLeviSubgroup := borel _
  let : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
  have hirr := h.isIrreducible
  let : Nontrivial δ.Space := hirr.1
  have hc (x : δ.Space) : Continuous fun m => δ.action m x :=
    δ.continuous_action.comp (continuous_id.prodMk continuous_const)
  obtain ⟨V, hV0, hVfin, hVinv⟩ :=
    Langlands.CompactUnitary.exists_finiteDimensional_invariant δ.action h.isUnitary hc
  let := hVfin
  have hV : V = ⊤ := (hirr.2 V V.closed_of_finiteDimensional hVinv).resolve_left hV0
  exact FiniteDimensional.of_surjective V.subtype fun x =>
    ⟨⟨x, hV ▸ Submodule.mem_top⟩, rfl⟩

variable (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

/-- Multiplication `z n` in the slice coordinates, valued in the inducing subgroup of `G`. -/
def inducingSubgroupCoordinate (x : P.leviSlice × P.nilradicalSubgroup) :
    P.inducingSubgroup :=
  ⟨(P.inducingSliceHomeomorph x : P.inducingSlice), (P.inducingSliceHomeomorph x).2⟩

@[simp] theorem coe_inducingSubgroupCoordinate (x : P.leviSlice × P.nilradicalSubgroup) :
    (P.inducingSubgroupCoordinate x : G) = (x.1.1 : G) * x.2 :=
  P.coe_inducingSliceHomeomorph_apply x

private theorem continuous_inducingSubgroupCoordinate :
    Continuous P.inducingSubgroupCoordinate :=
  ((continuous_subtype_val.comp continuous_subtype_val).comp
    P.inducingSliceHomeomorph.continuous).subtype_mk _

private def inducedKernelIntegrand (f : C_c(R.zeroGroup, ℂ))
    (x : P.leviSlice × P.nilradicalSubgroup) :
    C(R.maximalCompact × R.maximalCompact, δ.Space →L[ℂ] δ.Space) where
  toFun kk :=
    f (R.maximalCompactZeroGroupEquiv kk.1 * (P.inducingSliceHomeomorph x : R.zeroGroup) *
      (R.maximalCompactZeroGroupEquiv kk.2 : R.zeroGroup)⁻¹) •
        P.inducingRep δ ν (P.inducingSubgroupCoordinate x)
  continuous_toFun := by
    let e := R.maximalCompactZeroGroupEquiv
    have he : Continuous (fun k : R.maximalCompact => (e k : R.zeroGroup)) :=
      continuous_subtype_val.comp e.continuous
    exact (f.continuous.comp (((he.comp continuous_fst).mul continuous_const).mul
      (he.comp continuous_snd).inv)).smul continuous_const

private theorem continuous_inducedKernelIntegrand [FiniteDimensional ℂ δ.Space]
    (f : C_c(R.zeroGroup, ℂ)) : Continuous (P.inducedKernelIntegrand δ ν f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let e := R.maximalCompactZeroGroupEquiv
  have he : Continuous (fun k : R.maximalCompact => (e k : R.zeroGroup)) :=
    continuous_subtype_val.comp e.continuous
  have hx : Continuous (fun x : P.leviSlice × P.nilradicalSubgroup =>
      (P.inducingSliceHomeomorph x : R.zeroGroup)) :=
    continuous_subtype_val.comp P.inducingSliceHomeomorph.continuous
  have hδ : Continuous (fun s : P.inducingSubgroup => P.inducingRep δ ν s) := by
    apply continuous_clm_apply.mpr
    intro v
    have hact : Continuous (fun p : P.inducingSubgroup × δ.Space => P.inducingRep δ ν p.1 p.2) :=
      P.continuous_inducingRep_apply δ ν
    have hv : Continuous (fun s : P.inducingSubgroup => (s, v)) :=
      continuous_id.prodMk continuous_const
    have h := hact.comp hv
    exact h
  have hop : Continuous (fun x : P.leviSlice × P.nilradicalSubgroup =>
      P.inducingRep δ ν (P.inducingSubgroupCoordinate x)) :=
    hδ.comp P.continuous_inducingSubgroupCoordinate
  change Continuous (fun xk : (P.leviSlice × P.nilradicalSubgroup) ×
      (R.maximalCompact × R.maximalCompact) =>
    f (e xk.2.1 * (P.inducingSliceHomeomorph xk.1 : R.zeroGroup) *
      (e xk.2.2 : R.zeroGroup)⁻¹) • P.inducingRep δ ν (P.inducingSubgroupCoordinate xk.1))
  exact (f.continuous.comp (((he.comp (continuous_fst.comp continuous_snd)).mul
    (hx.comp continuous_fst)).mul (he.comp (continuous_snd.comp continuous_snd)).inv)).smul
      (hop.comp continuous_fst)

private theorem hasCompactSupport_inducedKernelIntegrand (f : C_c(R.zeroGroup, ℂ)) :
    HasCompactSupport (P.inducedKernelIntegrand δ ν f) := by
  let e (k : R.maximalCompact) : R.zeroGroup := R.maximalCompactZeroGroupEquiv k
  let q (x : P.leviSlice × P.nilradicalSubgroup) : R.zeroGroup := P.inducingSliceHomeomorph x
  have hK : IsCompact (Set.range e) :=
    isCompact_range (continuous_subtype_val.comp R.maximalCompactZeroGroupEquiv.continuous)
  have hX : Topology.IsClosedEmbedding q :=
    P.isClosed_inducingSlice.isClosedEmbedding_subtypeVal.comp
      P.inducingSliceHomeomorph.isClosedEmbedding
  apply HasCompactSupport.intro (hX.isCompact_preimage ((hK.mul f.hasCompactSupport).mul hK))
  intro x hx
  apply ContinuousMap.ext
  rintro ⟨k, k'⟩
  change f (e k * q x * (e k')⁻¹) • P.inducingRep δ ν (P.inducingSubgroupCoordinate x) = 0
  have hz : f (e k * q x * (e k')⁻¹) = 0 := by
    by_contra hn
    apply hx
    change q x ∈ Set.range e * tsupport f * Set.range e
    have he : e k⁻¹ * (e k * q x * (e k')⁻¹) * e k' = q x := by
      change ((R.maximalCompactZeroGroupEquiv k⁻¹ :
        R.maximalCompact.subgroupOf R.zeroGroup) : R.zeroGroup) * _ * _ = _
      rw [map_inv, Subgroup.coe_inv]
      change (e k)⁻¹ * (e k * q x * (e k')⁻¹) * e k' = q x
      group
    rw [← he]
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨k⁻¹, rfl⟩ (subset_tsupport f hn)) ⟨k', rfl⟩
  rw [hz, zero_smul]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μL : Measure P.leviSlice) (μN : Measure P.nilradicalSubgroup)

/-- The operator-valued kernel on `K × K` in the coordinates `g = k z n k'⁻¹`,
with the scalar from Haar disintegration omitted. -/
def inducedCompactPictureKernel (f : C_c(R.zeroGroup, ℂ)) :
    C(R.maximalCompact × R.maximalCompact, δ.Space →L[ℂ] δ.Space) :=
  ∫ x, P.inducedKernelIntegrand δ ν f x ∂(μL.prod μN)

/-- Pointwise evaluation of the finite-dimensional kernel as an integral over the Levi slice
and nilradical. -/
theorem inducedCompactPictureKernel_apply [FiniteDimensional ℂ δ.Space]
    [IsFiniteMeasureOnCompacts μL] [IsFiniteMeasureOnCompacts μN]
    (f : C_c(R.zeroGroup, ℂ)) (k k' : R.maximalCompact) :
    P.inducedCompactPictureKernel δ ν μL μN f (k, k') =
      ∫ x : P.leviSlice × P.nilradicalSubgroup,
        f (R.maximalCompactZeroGroupEquiv k * (P.inducingSliceHomeomorph x : R.zeroGroup) *
          (R.maximalCompactZeroGroupEquiv k' : R.zeroGroup)⁻¹) •
            P.inducingRep δ ν (P.inducingSubgroupCoordinate x) ∂(μL.prod μN) := by
  let := R.secondCountableTopology_zeroGroup
  let := R.secondCountableTopology
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  have h := (P.continuous_inducedKernelIntegrand δ ν f).integrable_of_hasCompactSupport
    (P.hasCompactSupport_inducedKernelIntegrand δ ν f) (μ := μL.prod μN)
  exact ContinuousMap.integral_apply h (k, k')

end Langlands.RealReductive.ParabolicPair
