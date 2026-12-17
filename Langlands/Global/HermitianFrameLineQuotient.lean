import Langlands.Global.AdelicGroupPolish
import Langlands.Global.HermitianFrameLineFiber
import Langlands.Global.SimilitudeIsomorphicCovolume
import Langlands.Global.SimilitudeEqualDomains

/-! # Rational quotient mass of the multiplier kernel -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Langlands.LinearLieGroup
open Module MeasureTheory
open scoped TensorProduct ENNReal NNReal Classical
open Langlands.QuotientIntegration Topology Set MeasureTheory.Measure
namespace Langlands.Global.WeilSiegel
attribute [local instance] finiteAdelicBorel
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private theorem quotient_mass_of_equiv
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : H ≃ₜ* G) {Δ : Subgroup H} {Γ : Subgroup G} (he : Δ.map e.toMonoidHom = Γ)
    (hd : IsDiscrete (Δ : Set H)) (η : Measure G) {δ : Measure (LeftQuotient Γ)}
    (hc : IsCompatible Γ η Measure.count δ) [(η.map e.symm).IsHaarMeasure]
    {v : ℝ≥0∞} (hv : LeftCosetSpace.HasFiniteDomainMass Δ (η.map e.symm) v) :
    δ univ = v := by
  have he' : Γ.map e.symm.toMonoidHom = Δ := by
    rw [← he]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact (show e.symm (e y) ∈ Δ by simpa using hy)
    · intro hx
      exact ⟨e x, ⟨x,hx,rfl⟩, e.symm_apply_apply x⟩
  obtain ⟨ζ,hζ,hv'⟩ := hv.compatible Δ hd _
  have hm := isCompatible_map_count e.symm he' η δ hc
  let : DiscreteTopology Δ := SetLike.isDiscrete_iff_discreteTopology.mp hd
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Δ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let : (Measure.count : Measure Δ).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  rw [← hv', ← hm.unique (Δ.isClosed_of_isDiscrete hd) hζ,
    Measure.map_apply (Homeomorph.measurable _) MeasurableSet.univ, preimage_univ]

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
local notation "L" => adelicFrameLineGroup σ a
attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup
private local instance (ρ : AlgebraInvolution ℚ B) : T2Space ρ.SlicePoints :=
  ρ.slicePoints_t2Space

namespace IsFrameAdjoint
variable {Q : Type*} [Group Q] {p : τ.SlicePoints →* Q} {j : Q → ℝˣ × Afˣ}
  (ht : IsFrameAdjoint σ (a:B) τ) (hc : HasSliceMultiplierCoordinates τ p j)
local notation "K" => p.rangeRestrict.ker
local notation "e" => ht.multiplierKernelEquiv (a := a) hc
local notation "Γ" => τ.rationalSliceSubgroup.subgroupOf K

/-- Transport the kernel measure to the adelic group of line isometries. -/
def frameLineKernelMeasure (η : Measure K) : Measure (adelicFrameLineGroup σ a) :=
  η.map (e).symm

/-- In the division case, the counting quotient of the kernel has the mass of
its line fundamental domain for the transported Haar measure. -/
theorem kernel_quotient_mass [IsSimpleRing B] (hdiv : ∀ x : B, x ≠ 0 → IsUnit x)
    {η : Measure K} [η.IsHaarMeasure] {δ : Measure (LeftQuotient Γ)}
    (hδ : IsCompatible Γ η Measure.count δ) :
    δ univ = ht.frameLineKernelMeasure (a := a) hc η (frameLineDomain σ a) := by
  let : LocallyCompactSpace K := (e).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology K := (e).symm.toHomeomorph.isEmbedding.secondCountableTopology
  let : (η.map (e).symm).IsHaarMeasure := (e).symm.isHaarMeasure_map η
  let : PolishSpace L := locallyCompactGroup_polishSpace _
  exact quotient_mass_of_equiv (e) (ht.map_frameLineDiagonal_multiplierKernelEquiv (a := a) hc)
    (isDiscrete_frameLineDiagonal σ a) η hδ (frameLineDomain_finite σ a ht.unit hdiv _)

end IsFrameAdjoint
end Langlands.Global.WeilSiegel
