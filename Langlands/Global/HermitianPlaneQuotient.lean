import Langlands.Global.HermitianAdelicPlane
import Langlands.Global.HermitianFrameLineQuotient
import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # The multiplier kernel quotient as an adelic plane quotient -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Langlands.LinearLieGroup
open Module MeasureTheory
open scoped TensorProduct ENNReal NNReal Classical
open Langlands.QuotientIntegration Topology Set MeasureTheory.Measure
namespace Langlands.Global.WeilSiegel
open LeftCosetSpace
attribute [local instance] finiteAdelicBorel
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- A compatible counting quotient has the mass of the image fundamental domain,
without a finiteness assumption on that mass. -/
theorem counting_quotient_mass_map
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (e : G ≃ₜ* H) {Γ : Subgroup G} {Δ : Subgroup H} (he : Γ.map e.toMonoidHom = Δ)
    (hd : IsDiscrete (Δ : Set H)) {η : Measure G} [η.IsHaarMeasure]
    {δ : Measure (LeftQuotient Γ)} (hc : IsCompatible Γ η Measure.count δ) :
    δ univ = η.map e (fundamentalDomain Δ hd) := by
  let : DiscreteTopology Δ := SetLike.isDiscrete_iff_discreteTopology.mp hd
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Δ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let D := fundamentalDomain Δ hd
  have hm : MeasurableSet D := measurableSet_fundamentalDomain Δ hd
  have hn : IsNormalizingFunction Δ Measure.count (D.indicator fun _ => (1 : ℝ≥0∞)) := by
    refine (isNormalizingFunction_count_iff _ _).mpr ⟨measurable_const.indicator hm,fun g => ?_⟩
    obtain ⟨y,hy,huniq⟩ := fundamentalDomain_unique Δ hd g
    rw [tsum_eq_single y, Set.indicator_of_mem hy]
    intro z hz
    exact Set.indicator_of_notMem (fun h => hz (huniq z h)) _
  have h := isCompatible_map_count e he η δ hc
  have hr := h.lintegral_eq_lintegral_mul_comp (Δ.isClosed_of_isDiscrete hd) hn
    (φ := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, lintegral_indicator hm, Measure.restrict_apply_univ,
    Measure.map_apply (Homeomorph.measurable _) MeasurableSet.univ, preimage_univ] at hr
  exact hr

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

/-- The two local line identifications with the unitary group of the adjoint. -/
def adelicEquiv (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ) :
    adelicFrameLineGroup σ a ≃ₜ* adelicUnitary τ := by
  let r := (ht.baseChange ℝ).continuousEquiv
  let f := (ht.baseChange Af).continuousEquiv
  exact ⟨r.toMulEquiv.prodCongr f.toMulEquiv, r.continuous.prodMap f.continuous,
    r.symm.continuous.prodMap f.symm.continuous⟩

variable (ht : IsFrameAdjoint σ (a:B) τ)

omit [Module.Finite ℚ B] in
theorem map_frameLineDiagonal_adelicEquiv :
    (frameLineDiagonal σ a).range.map (ht.adelicEquiv a).toMonoidHom =
      (unitaryDiagonal τ).range := by
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨ht.equiv y,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := ht.equiv.surjective y
    exact ⟨_,⟨z,rfl⟩,rfl⟩

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
  {θ : AlgebraInvolution ℚ D} {e : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {d : Option ι → D}
  (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none)
local notation "P" => adelicPlaneStabilizer θ (d ∘ some) b
local notation "Δ" => planeDiagonal θ (d ∘ some) b

/-- Pass from the two line groups to the two plane stabilizers. -/
def linePlaneEquiv (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none) :
    adelicFrameLineGroup σ a ≃ₜ* adelicPlaneStabilizer θ (d ∘ some) b :=
  (ht.adelicEquiv a).trans (h.adelicPlaneEquiv b hb)

local notation "F" => ht.linePlaneEquiv a h b hb

theorem map_frameLineDiagonal_linePlaneEquiv :
    (frameLineDiagonal σ a).range.map (F).toMonoidHom = Δ := by
  change (frameLineDiagonal σ a).range.map
    ((h.adelicPlaneEquiv b hb).toMonoidHom.comp (ht.adelicEquiv a).toMonoidHom) = _
  rw [← Subgroup.map_map, ht.map_frameLineDiagonal_adelicEquiv]
  exact h.map_unitaryDiagonal_adelicPlaneEquiv b hb

include ht h hb in
theorem isDiscrete_planeDiagonal : IsDiscrete (Δ : Set P) := by
  rw [← ht.map_frameLineDiagonal_linePlaneEquiv h b hb]
  exact (isDiscrete_frameLineDiagonal σ a).image (F).toHomeomorph.isInducing

/-- Measure on the adelic stabilizer obtained from the real slice and finite line Haar. -/
def planeProduct (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (h : IsDiagonalChart τ θ e d) (b : D) (hb : b + θ b = d none)
    (ν : Measure τ.realSlice)
    (ρ : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B)))) :
    Measure (adelicPlaneStabilizer θ (d ∘ some) b) :=
  (frameLineProduct a ht ν ρ).map (ht.linePlaneEquiv a h b hb)

variable {Q : Type*} [Group Q] {p : τ.SlicePoints →* Q} {j : Q → ℝˣ × Afˣ}
  (hc : HasSliceMultiplierCoordinates τ p j)
local notation "K" => p.rangeRestrict.ker
local notation "E" => ht.multiplierKernelEquiv (a := a) hc
local notation "Γ" => τ.rationalSliceSubgroup.subgroupOf K

omit [DecidableEq ι] in
theorem secondCountable_extendedPlaneStabilizer (θ : AlgebraInvolution ℚ D) (c : ι → D)
    (b : D) (S : Type) [CommRing S] [Algebra ℚ S] [TopologicalSpace S] [IsTopologicalRing S]
    [SecondCountableTopology S] : SecondCountableTopology (extendedPlaneStabilizer θ c b S) := by
  apply IsEmbedding.subtypeVal.secondCountableTopology

attribute [local instance] secondCountable_extendedPlaneStabilizer

/-- The kernel quotient mass equals the mass of a plane fundamental domain
for the transported kernel measure. -/
theorem kernel_plane_mass {η : Measure K} [η.IsHaarMeasure]
    {δ : Measure (LeftQuotient Γ)} (hδ : IsCompatible Γ η Measure.count δ) :
    δ univ = (η.map (E).symm).map (F)
      (fundamentalDomain Δ (ht.isDiscrete_planeDiagonal h b hb)) := by
  let : LocallyCompactSpace P := (F).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : T2Space P := (F).toHomeomorph.t2Space
  let f := (E).symm.trans (F)
  have he : (Γ).map f.toMonoidHom = Δ := by
    rw [← ht.map_frameLineDiagonal_multiplierKernelEquiv (a := a) hc, Subgroup.map_map]
    have hcomp : f.toMonoidHom.comp (E).toMonoidHom = (F).toMonoidHom := by
      refine MonoidHom.ext fun x => ?_
      exact congrArg (F) ((E).symm_apply_apply x)
    rw [hcomp, ht.map_frameLineDiagonal_linePlaneEquiv h b hb]
  have hm : (η.map (E).symm).map (F) = η.map f :=
    Measure.map_map (F).continuous.measurable (E).symm.continuous.measurable
  rw [hm]
  exact counting_quotient_mass_map f he (ht.isDiscrete_planeDiagonal h b hb) hδ

end IsFrameAdjoint
end Langlands.Global.WeilSiegel
