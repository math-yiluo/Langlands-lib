import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTermReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralIdentityProof

/-! # The common-Levi constant term of an actual semistandard wave packet

The two weak-integral theorems identify the constant term at the pair of identities.
Translation of the section gives the formula at every pair of ambient arguments.
-/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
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

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Waldspurger VI.4.1(ii).** Under the hypotheses of `CommonLeviConstantTermStatement`,
the radical integrand and each Weyl orbit integrand are integrable. The normalized induced
constant term of the one-orbit packet along a parabolic with the same literal Levi is the
source-scaled integral of the Weyl sum, at every pair of ambient arguments. -/
theorem commonLeviConstantTerm :
    CommonLeviConstantTermStatement C hindex Q hK hPK ρ hi :=
  commonLeviConstantTermStatement_of_weakIntegral C hindex Q hK hPK ρ hi
    (commonLeviWeakIntegral C hindex Q hK hPK ρ hi)
    (commonLeviWeakIntegralIdentity C hindex Q hK hPK ρ hi)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
