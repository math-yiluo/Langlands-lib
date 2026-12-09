import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralIdentityReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularizationPolynomialProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakLimitProof

/-! # The weak-term integral as the scaled Weyl sum: proof

Waldspurger, Proposition VI.4.1(ii), evaluation of `X^w` (printed pp. 310–313): the
integrability of the regularized integrands and the almost-everywhere limit of the
regularized inner integrals give `CommonLeviWeakIntegralIdentityStatement` through
`commonLeviWeakIntegralIdentity_of_regularized`.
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

/-- **Waldspurger VI.4.1(ii), evaluation of `X^w`, pp. 310–313.** Under the hypotheses of
`CommonLeviWeakIntegralIdentityStatement`, whenever the weak-term integrand of the actual
wave packets is integrable on the radical `U'`, its integral is `γ(G|M) c(G|M)²` times the
orbit integral of the sum over Weyl conjugates of the normalized comparisons at the pair of
identities. -/
theorem commonLeviWeakIntegralIdentity :
    CommonLeviWeakIntegralIdentityStatement C hindex Q hK hPK ρ hi :=
  commonLeviWeakIntegralIdentity_of_regularized C hindex Q hK hPK ρ hi
    (commonLeviRegularizedWeakIntegrability C hindex Q hK hPK ρ hi)
    (commonLeviRegularizedWeakLimit C hindex Q hK hPK ρ hi)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
