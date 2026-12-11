import Langlands.Representation.Archimedean.CoverInducedSectionSplitQuotient
import Langlands.Representation.Archimedean.CoverInductionInStagesSurjectivity
import Langlands.Representation.Archimedean.CoverSchwartzPreimagesRefinement

/-! # Holomorphic Schwartz preimages from a surjection on the covering Levi -/

set_option autoImplicit false

noncomputable section

open Function MeasureTheory MeasureTheory.Measure TopologicalSpace
open Langlands.Archimedean Langlands.HarmonicAnalysis.Distribution.RenardHecke
open scoped _root_.Topology

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (h : P.IsMinimalRefinement S)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (σ : P.coverM p →* (V →L[ℂ] V))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (τ : S.coverM p →* (W →L[ℂ] W))

local notation "M" => P.coverM p
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "D" => P.zeroLeviFullParabolic
local notation "σD" => P.zeroLeviFullParabolicRep p σ
local notation "T" => zeroLeviRefinement h
local notation "τT" => τ.comp (coverMRefinementInclusion p h)
local notation "K" => P.zeroLevi.coverMaximalCompact q

/-- Evaluate a map into full-Levi sections at the identity of the covering
Levi to obtain a map to the inducing space. -/
def fullLeviSectionEvaluation {η : (T).ComplexDual}
    (A : (T).inducedSmooth q τT η →ₗ[ℂ] (D).inducedSmooth q σD 0) :
    (T).inducedSmooth q τT η →ₗ[ℂ] V :=
  (LinearMap.proj (1 : M)).comp (((D).inducedSmooth q σD 0).subtype.comp A)

variable [CompleteSpace V] [CompleteSpace W] (hp : IsFiniteCentralCover p)

include hp in
set_option maxHeartbeats 1500000 in
/-- A continuous surjective intertwiner from the minimal refinement on
the covering Levi to the full-Levi sections gives holomorphic Schwartz
preimages for the ambient induction. -/
theorem hasHolomorphicSchwartzPreimages_of_leviSurjection
    (hτ : IsAdmissibleUnitaryInducingData p S τ) (hσ : ∀ m v, ‖σ m v‖ = ‖v‖)
    {η : (T).ComplexDual}
    (A : (T).inducedSmooth q τT η →ₗ[ℂ] (D).inducedSmooth q σD 0)
    (hA : Continuous[coverInducedSectionTopology q T τT η, coverInducedSectionTopology q D σD 0] A)
    (hAg : ∀ (l : M) F, A ((T).inducedSectionLeftTranslate q τT η l F) =
      (D).inducedSectionLeftTranslate q σD 0 l (A F))
    (hAsurj : Surjective A) : HasHolomorphicSchwartzPreimages p P σ := by
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : SecondCountableTopology E := hp.secondCountableTopology
  let hq := hp.subgroupCover P.zeroLeviSubgroup
  let : CompactSpace ↥(R.coverMaximalCompact p) :=
    isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : CompactSpace ↥K :=
    isCompact_iff_compactSpace.mp (P.zeroLevi.isCompact_coverMaximalCompact q hq)
  let : T2Space ↥K := inferInstanceAs (T2Space ↥K)
  let : SecondCountableTopology ↥(P.zeroLeviSubgroup.comap p) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology ↥K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : MeasurableSpace ↥K := borel K
  let : BorelSpace ↥K := ⟨rfl⟩
  let μ : Measure ↥K := haarMeasure (⊤ : PositiveCompacts ↥K)
  let : IsHaarMeasure μ := isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure μ := isProbabilityMeasure_haarMeasure_top
  have hT : IsMinimalParabolicPair T :=
    (isMinimal_iff_isMinimalParabolicPair T).mp (isMinimal_zeroLeviRefinement h)
  have hτT (m : (T).coverM q) (w : W) : ‖(τT) m w‖ = ‖w‖ :=
    hτ.2.2.2 (coverMRefinementInclusion p h m) w
  have hσD (m : (D).coverM q) (v : V) : ‖(σD) m v‖ = ‖v‖ := hσ m.val v
  let sec := inducedSectionEquivariantRightInverse q hq T D hT τT hτT σD hσD μ η A hA
    (fun k => hAg k.val) hAsurj
  let J := fullLeviSectionEvaluation p h σ τ A
  have hJcont : Continuous[coverInducedSectionTopology q T τT η, inferInstance] J := by
    let : TopologicalSpace ↥((T).inducedSmooth q τT η) := coverInducedSectionTopology q T τT η
    let : TopologicalSpace ↥((D).inducedSmooth q σD 0) := coverInducedSectionTopology q D σD 0
    exact ((continuous_coverInducedSectionRightWord q D σD 0 []).comp hA).eval
      (continuous_const (y := (1 : K)))
  obtain ⟨I, C, _, hB⟩ := exists_coverInducedSectionFiniteBound q T τT J hJcont
  have hJ (l : P.zeroLeviSubgroup.comap p) F :
      J ((T).inducedSectionLeftTranslate q τT η l F) = σ (show M from l) (J F) := by
    let m : M := l
    change (A ((T).inducedSectionLeftTranslate q τT η l F)).val 1 = σ m ((A F).val 1)
    rw [hAg l]
    change (A F).val (l⁻¹ * 1) = σ m ((A F).val 1)
    calc
      _ = (A F).val l⁻¹ := congrArg (A F).val (mul_one _)
      _ = σ (m⁻¹)⁻¹ ((A F).val 1) :=
        P.zeroLeviFullParabolic_section_apply p σ hp (A F) m⁻¹
      _ = _ := by rw [inv_inv]
  have hsec (F : (D).inducedSmooth q σD 0) : J (sec.val F) = F.val 1 :=
    congrArg (fun f : (D).inducedSmooth q σD 0 => f.val 1) (sec.property.2.1 F)
  have hmap := refinedLeviCompactMap_surjective_of_leviSection p hp σ h τ
    sec.val sec.property.1 J I hB hJ sec.property.2.2 hsec
  exact hasHolomorphicSchwartzPreimages_of_refinedLeviSurjective p hp h τ σ J I hB hJ hσ hmap hτ

end Langlands.RealReductive.ParabolicPair
