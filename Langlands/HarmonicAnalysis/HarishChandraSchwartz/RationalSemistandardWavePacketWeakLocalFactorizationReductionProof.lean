import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakLocalFactorizationReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakZetaAssembly

/-! # The local factorization from the intertwining expansion, pole data, and limit -/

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

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
    OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- Assemble the five clauses of local factorization from the three intertwining
propositions using the finite product of shifted root ratios. -/
theorem commonLeviRegularizedWeakLocalFactorizationReduction :
    CommonLeviRegularizedWeakLocalFactorizationReductionStatement C hindex Q hK hPK ρ hi := by
  intro hExpansion hPole hLimit hgen hρ hvert hcompat hhaar hschw τ hτ t q hq hnorm W
    lift hlift hFactor v m ω₀
  let := hG.finite_relativeWeylGroup i hi
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨N₀, hN₀, ε₀, hε₀, r, e, B, ℓ, f, h, g, hfCont, hfZero, hfBound, hh, hg, hData⟩ :=
    hPole hgen hρ hvert hcompat hhaar hschw t q hq hnorm lift hlift v m ω₀
  have hY := hExpansion hgen hρ hvert hcompat hhaar hschw τ hτ t q hq hnorm lift hlift hFactor v m
  have hL := hLimit hgen hρ hvert hcompat hhaar hschw t q hq hnorm lift hlift v m
  refine ⟨N₀, hN₀, ε₀, hε₀, exists_zeta_factorization_of_poleData
    (GlobalSynthesis.componentOrbitMeasure a ha mu hindex t)
    (fun ω ε => commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω)
    (fun ω => sourceWeylScale hG C.presentation hK t.1 •
      semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
        (fun w => constantTermWeylOrbit C (lift w) v ω 1 m))
    (GlobalForm.componentDensity hG a ha mu C.presentation Q t)
    (fun s ω ε => commonLeviRegularizedWeakIntertwiningTerm C hi (lift s) v m ω ε)
    hε₀ B ℓ e f h g hfCont hfZero hfBound hh hg ?_ ?_ ?_ ?_ ?_⟩
  · filter_upwards [hData] with ω hω hmem
    exact (hω hmem).1
  · filter_upwards [hData] with ω hω hmem
    exact (hω hmem).2.1
  · filter_upwards [hData] with ω hω hmem
    exact (hω hmem).2.2
  · filter_upwards [hY] with ω hω _ ε hε
    exact hω ε hε.1
  · filter_upwards [hL] with ω hω _
    exact hω

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
