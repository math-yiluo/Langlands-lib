import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCommonLeviWeakPacketDecayProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeIwasawaWeightProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegrabilityReduction

/-! # Integrability of the common-Levi weak integrand on the radical

This module proves `CommonLeviWeakIntegrabilityStatement` by applying
`commonLeviWeakIntegrabilityStatement_of_inputs` to the common-Levi packet decay
`commonLeviWeakPacketDecayStatement` (Waldspurger VI.3 (5)) and the integrable majorant
`oppositeIwasawaLeviWeightIntegrability` (Lemma II.4.3 with Lemma II.3.4). -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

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

/-- **Convergence of `X^w`** (Waldspurger, proof of VI.4.1(ii), p. 310). For an index whose
literal Levi is that of the component, the weak integrand `e'` is integrable on the radical `U'`
with respect to the Haar measure normalized on `U' ∩ K`. -/
theorem commonLeviWeakIntegrability :
    CommonLeviWeakIntegrabilityStatement C hindex Q hK hPK ρ hi :=
  commonLeviWeakIntegrabilityStatement_of_inputs C hindex Q hK hPK ρ hi
    (commonLeviWeakPacketDecayStatement C hindex Q hK hPK ρ hi)
    (oppositeIwasawaLeviWeightIntegrability hG ν hK ρ hi)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
