import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakPoleData
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakTermLocal
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitConullChart
import Langlands.Representation.Plancherel.FiniteCharacterQuotientMeasure

/-! # Root factors for the regularized weak intertwining terms: proof -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "Orbit" => GlobalForm.OrbitPoint a ha mu

/-- Waldspurger VI.4.1(ii), pp. 312–313: near each orbit point the component density and the
regularized intertwining terms of all Weyl elements have a common root factor. -/
theorem commonLeviRegularizedWeakPoleData :
    CommonLeviRegularizedWeakPoleDataStatement C hindex Q hK hPK ρ hi := by
  intro hν hρ hvert hsrc hquot hschw t q hlevi hnorm W lift hlift v m ω₀
  have := hG.finite_relativeWeylGroup i hi
  -- the Weyl set is nonempty: the class of the identity
  have hW : Nonempty W := by
    refine ⟨Quotient.mk _ ⟨QuotientGroup.mk (1 : normalizerPoints i), ?_⟩⟩
    refine (mk_mem_semistandardWeylConjugacySet_iff i _ _ _ 1).mpr ?_
    change t.1.levi.comap (G.innerIso ((1 : normalizerPoints i) : Over.mk (𝟙 _) ⟶ G.X)).inv =
      q.levi
    rw [OneMemClass.coe_one, ← innerIso_inv_hom, inv_one, innerIso_one_hom,
      SubgroupFunctor.comap_id, hlevi]
  obtain ⟨w₀⟩ := hW
  obtain ⟨ℓx, hh, hℓc, hℓae, hhc, hdens, hloc⟩ :=
    exists_referenceChart C hi Q hindex (lift w₀) hν hsrc v m
  have hfin : Finite (discreteSeriesStabilizer ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (chosenLeviModel t.1).normCharacters
      (discreteSeriesClass ((chosenLeviModel t.1).splitCenter (a t.1))
        ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
        (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
          (mu t.1) t.2))) :=
    SourceMeasure.finite_literalDiscreteSeriesStabilizer (chosenLeviModel t.1) (a t.1) (ha t.1)
      (hindex t.1) (mu t.1) _
  refine exists_poleData_of_chart
    (discreteSeriesOrbitMap ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (chosenLeviModel t.1).normCharacters
      (discreteSeriesClass ((chosenLeviModel t.1).splitCenter (a t.1))
        ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
        (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
          (mu t.1) t.2)))
    ?_ ?_ (discreteSeriesStabilizer ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (chosenLeviModel t.1).normCharacters
      (discreteSeriesClass ((chosenLeviModel t.1).splitCenter (a t.1))
        ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
        (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1)
          (mu t.1) t.2)) : Set _) (Set.toFinite _) ?_
    (fun E hE hconull P hP =>
      GlobalSynthesis.ae_componentOrbit_of_unitaryOpen a ha mu hindex t hE hconull hP)
    ℓx hh hℓc hℓae hhc (GlobalForm.componentDensity hG a ha mu C.presentation Q t) hdens
    (fun w ω ε => commonLeviRegularizedWeakIntertwiningTerm C hi (lift w) v m ω ε)
    (fun w x₀ => hloc (lift w) x₀) ω₀
  · exact (Homeomorph.isLocalHomeomorph _).comp (isLocalHomeomorph_finiteCharacterQuotient _)
  · exact (isOpenQuotientMap_discreteSeriesOrbitMap _ _ _ _ _).surjective
  · intro x y hxy
    have h1 := QuotientGroup.eq.mp ((discreteSeriesOrbitHomeomorph _ _ _ _ _).injective hxy)
    refine ⟨x * y⁻¹, ?_, (inv_mul_cancel_right x y).symm⟩
    have h2 := Subgroup.inv_mem _ h1
    rwa [mul_inv_rev, inv_inv, mul_comm] at h2

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
