import Langlands.Representation.Archimedean.CoverInducedCompactSplitQuotient
import Langlands.Representation.Archimedean.CoverInductionInStagesIntegrated
import Langlands.Representation.Archimedean.CoverMinimalSchwartzPreimagesChamber

/-! # Holomorphic Schwartz preimages from a surjective refinement -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure TopologicalSpace
open Langlands.Archimedean Langlands.HarmonicAnalysis.Distribution.RenardHecke

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p) (h : P.IsMinimalRefinement S)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  (τ : S.coverM p →* (W →L[ℂ] W))
  [CompactSpace ↥(P.zeroLevi.coverMaximalCompact (subgroupCover p P.zeroLeviSubgroup))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {η : (zeroLeviRefinement h).ComplexDual} (σ : P.coverM p →* (V →L[ℂ] V))
  (J : (zeroLeviRefinement h).inducedSmooth (subgroupCover p P.zeroLeviSubgroup)
    (τ.comp (coverMRefinementInclusion p h)) η →ₗ[ℂ] V)
  (I : Finset (List ↥P.zeroLevi.lieAlgebra)) {C : ℝ}
  (hB : ∀ F, ‖J F‖ ≤ C * ‖fun i : I =>
    coverInducedSectionRightWord (subgroupCover p P.zeroLeviSubgroup) (zeroLeviRefinement h)
      (τ.comp (coverMRefinementInclusion p h)) η i.val F‖)
  (hJ : ∀ (l : P.zeroLeviSubgroup.comap p) F,
    J ((zeroLeviRefinement h).inducedSectionLeftTranslate (subgroupCover p P.zeroLeviSubgroup)
      (τ.comp (coverMRefinementInclusion p h)) η l F) = σ (show P.coverM p from l) (J F))

variable
  (hσ : ∀ m v, ‖σ m v‖ = ‖v‖)
  (hSurj : letI : CompactSpace (R.coverMaximalCompact p) :=
      isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
    Surjective (refinedLeviCompactMap p h τ hp σ J I hB hJ))

/-- A surjective compact map induced by a bounded Levi intertwiner yields a
split quotient of the induced families via normalized compact Haar measure. -/
def refinedLeviFamilyQuotientOfSurjective (hτ : ∀ m w, ‖τ m w‖ = ‖w‖) :
    CoverInducedFamilyQuotient p S P τ σ := by
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : SecondCountableTopology E := hp.secondCountableTopology
  let K := R.coverMaximalCompact p
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : SecondCountableTopology K :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let κ : Measure K := haarMeasure (⊤ : PositiveCompacts K)
  let : IsHaarMeasure κ := isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure κ := isProbabilityMeasure_haarMeasure_top
  have hS : IsMinimalParabolicPair S := (isMinimal_iff_isMinimalParabolicPair S).mp h.1
  let A := refinedLeviCompactContinuousMap p h τ hp σ J I hB hJ
  have hA (k : K) (x : InducedFamilyCompactPicture p S τ) :
      A (inducedFamilyCompactAction p S τ k x) = inducedFamilyCompactAction p P σ k (A x) :=
    congrArg (fun L : InducedFamilyCompactPicture p S τ →ₗ[ℂ]
      InducedFamilyCompactPicture p P σ => L x)
      ((refinedLeviCompactIntertwiner p h τ hp σ J I hB hJ).isIntertwining' k)
  let sec := inducedFamilyCompactRightInverse p hp S P hS τ hτ σ hσ κ A hA hSurj
  exact refinedLeviFamilyQuotient p h τ hp σ J I hB hJ sec.val sec.property

include hσ hSurj in
/-- A derivative-bounded Levi intertwiner with surjective compact map
transfers holomorphic Schwartz preimages from the minimal refinement. -/
theorem hasHolomorphicSchwartzPreimages_of_refinedLeviSurjective
    (hτ : IsAdmissibleUnitaryInducingData p S τ) : HasHolomorphicSchwartzPreimages p P σ := by
  have hS : IsMinimalParabolicPair S := (isMinimal_iff_isMinimalParabolicPair S).mp h.1
  exact hasHolomorphicSchwartzPreimages_of_coverInducedFamilyQuotient p S P τ σ
    (refinedLeviFamilyQuotientOfSurjective p hp h τ σ J I hB hJ hσ hSurj hτ.2.2.2)
    (hasHolomorphicSchwartzPreimages_of_minimal p S τ hp hS hτ)

end Langlands.RealReductive.ParabolicPair
