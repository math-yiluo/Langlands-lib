import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeThresholdProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketPositiveConstantTermDecayProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRadicalIntegrabilityProof

/-! # The common-Levi constant term as a weak-term integral

This module proves `CommonLeviWeakIntegralStatement` (Waldspurger, proof of VI.4.1(ii),
steps (1)–(5) and the convergence of `X^w`) by applying
`commonLeviWeakIntegralStatement_of_inputs` to the proofs of its four analytic inputs:
the opposite constant-term threshold `oppositeConstantTermThreshold`, the decay of the positive
constant term `oppositePositiveConstantTermDecay`, the orbit integrability of the weak constant
terms `oppositeWeakConstantTermIntegrability`, and the integrability of the weak integrand on
the radical `commonLeviWeakIntegrability`. -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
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

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **The constant term as a weak-term integral** (Waldspurger VI.4.1, proof of (ii), steps
(1)–(5) and the convergence of `X^w`). For an actual semistandard wave packet and an index `q`
with the same literal Levi, the weak integrand is integrable on the radical `U'` and the constant
term of the packet at the pair of identities is its integral. -/
theorem commonLeviWeakIntegral :
    CommonLeviWeakIntegralStatement C hindex Q hK hPK ρ hi :=
  commonLeviWeakIntegralStatement_of_inputs C hindex Q hK hPK ρ hi
    (oppositeConstantTermThreshold C hindex Q hK hPK ρ hi)
    (oppositePositiveConstantTermDecay C hindex Q hK hPK ρ hi)
    (oppositeWeakConstantTermIntegrability C hindex Q hK hPK ρ hi)
    (commonLeviWeakIntegrability C hindex Q hK hPK ρ hi)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
