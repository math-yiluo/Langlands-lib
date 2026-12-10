import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Representation.Archimedean.CoverMinimalSchwartzSplitSeries
import Langlands.Representation.Archimedean.FiniteCoverTopology
import Langlands.Representation.Archimedean.HolomorphicFamilyCasselmanWallachStatement
import Langlands.Representation.RealReductive.InductionRepresentation

/-! # Holomorphic Schwartz preimages for an ambient-regular minimal pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.RealReductive Langlands.HarmonicAnalysis.Distribution.RenardHecke
  MeasureTheory MeasureTheory.Measure Set

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (σ : P.coverM p →* (V →L[ℂ] V))

/-- The compact restriction of a smooth section with finite compact translation span,
as a vector of the common compact-finite picture. -/
def inducedFamilyKFiniteOfFiniteOrbit (F : P.inducedSmooth p σ 0)
    (hF : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun g : R.coverMaximalCompact p => fun k : R.coverMaximalCompact p =>
        F.val (↑(g⁻¹ * k) : E)))) :
    inducedFamilyKFinite p P σ :=
  let v : InducedFamilyCompactPicture p P σ := ⟨inducedCompactRestriction p P σ 0 F, ⟨F, rfl⟩⟩
  ⟨v, mem_inducedFamilyKFinite_of_finiteOrbit p P σ v hF⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- The minimal split construction gives holomorphic Schwartz preimages for
each Haar measure on the finite central cover. -/
theorem hasHolomorphicSchwartzPreimages_of_minimal_ambientRegular
    (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
    (hr : P.IsAmbientRegular) (hσ : IsAdmissibleUnitaryInducingData p P σ) :
    HasHolomorphicSchwartzPreimages p P σ := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  intro μ hμ Q hQ
  let : IsHaarMeasure μ := hμ
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : LocallyCompactSpace E := hp.locallyCompactSpace
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : LocallyCompactSpace (P.coverContractingParabolic p) :=
    P.locallyCompactSpace_coverContractingParabolic p hp
  let : MeasurableSpace (P.CoverCompactQuotient p) := borel _
  let : BorelSpace (P.CoverCompactQuotient p) := ⟨rfl⟩
  let : MeasurableSpace P.oppositePair.nilradicalLieSpace := borel _
  let : BorelSpace P.oppositePair.nilradicalLieSpace := ⟨rfl⟩
  let K := R.coverMaximalCompact p
  let L := (P.coverM p).comap K.subtype
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : CompactSpace L :=
    isCompact_iff_compactSpace.mp (P.isCompact_coverM_comap_coverMaximalCompact p hp hP)
  let κ : Measure K := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  let η : Measure L := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts L)
  let : IsHaarMeasure κ := isHaarMeasure_haarMeasure _
  let : IsHaarMeasure η := isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure κ := isProbabilityMeasure_haarMeasure_top
  let : IsProbabilityMeasure η := isProbabilityMeasure_haarMeasure_top
  let : κ.IsMulRightInvariant := isMulRightInvariant_of_compact κ
  let : κ.IsInvInvariant := isInvInvariant_of_compact κ
  let : η.IsMulRightInvariant := isMulRightInvariant_of_compact η
  let : FiniteDimensional ℂ V :=
    finiteDimensional_inducingSpace_of_minimal p P σ hp hP hσ.1 hσ.2.2.2 hσ.2.1
  let b := Module.finBasis ℝ R.realKAlgebra
  obtain ⟨D⟩ := P.nonempty_coverMinimalHolomorphicSplitData p hp hP σ κ b η
    hσ.1 hσ.2.2.2 hσ.2.1 hr hQ
  obtain ⟨solution⟩ := ParabolicPair.CoverMinimalHolomorphicSplitData.nonempty_schwartzSplitSolution
    P p hp hP σ μ κ b D
  have hfinite : FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      fun g k : K => (D.inducedGenerator 0).val (↑(g⁻¹ * k) : E))) := by
    have htranslates :
        (fun g k : K => (D.inducedGenerator 0).val (↑(g⁻¹ * k) : E)) =
          fun g k => D.generator (g⁻¹ * k) :=
      funext fun g => funext fun k => D.restrict_inducedGenerator 0 (g⁻¹ * k)
    rw [htranslates]
    exact D.generator_finiteOrbit
  let ξ := inducedFamilyKFiniteOfFiniteOrbit p P σ (D.inducedGenerator 0) hfinite
  have hξ (k : K) : ξ.val k = D.generator k := D.restrict_inducedGenerator 0 k
  refine ⟨ξ, interior D.neighborhood, solution.preimage, isOpen_interior,
    D.subset_interior, solution.continuousOn_preimage, solution.holomorphicOn_preimage, ?_⟩
  intro ν hν
  refine ⟨D.inducedGenerator ν, funext fun k => (D.restrict_inducedGenerator ν k).trans (hξ k).symm,
    fun u k => ?_⟩
  obtain ⟨hint, heval⟩ := P.coverMinimalSchwartzIntegratedAction_apply_induced p hp hP μ ν σ
    (D.inducedGenerator ν) D.generator (D.restrict_inducedGenerator ν) (solution.preimage ν u) k
  refine ⟨hint, heval.symm.trans ?_⟩
  exact congrArg (fun f : C(K, V) => f k) (solution.integrated_preimage ν hν u)

end Langlands.Archimedean
