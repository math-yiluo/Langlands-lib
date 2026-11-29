import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketFourier
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalSemistandardComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionTargets
import Langlands.GroupScheme.Rational.SemistandardProperLeviRank

/-! # Vanishing of the lower nonconjugate constant term of a wave packet -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {ν : cocharacterLattice S}
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ p, IsAffine (T p).X.left]
  (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, (rationalPoints.map (a p)).range.Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
  [∀ p, (mu p).IsHaarMeasure]
  (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
  (rs : ∀ p : SemistandardSpectralIndex i, CocharacterPresentation hG p)
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu, OrbitPacketData (rs t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2))

private local instance chosenLeviRankAffine (p : SemistandardSpectralIndex i) :
    IsAffineHom (chosenLeviModel p).scheme.X.hom := (chosenLeviModel p).reductive.isAffineHom

set_option hygiene false in
local notation "rankLevi" p:max =>
  relativeRootRank (semistandardLeviSplitTorus p (chosenLeviModel p).represents)

set_option maxRecDepth 4096 in
/-- The lower-or-equal-rank nonconjugate vanishing of Waldspurger VI.4.1(i),
with the convergent actual constant-term integral at the common source compact. -/
def NonconjugateConstantTermVanishingStatement : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d rs Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ∀ (hmem : ComponentSchwartzMembershipStatement hG a ha mu d rs hindex Q hK hPK ρ)
    (t : RationalSemistandardTheta.{u, uV} a ha mu)
    (v : rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d t)
    (q : SemistandardSpectralIndex i),
    rankLevi q ≤ rankLevi t.1 → ¬ LevisConjugate t.1 q →
    let f := schwartzPacket hG a ha mu d rs hindex Q hK hPK ρ hmem t v
    let muU := subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)
    ∀ g : rationalPoints G × rationalPoints G,
      (∀ m : levi q, Integrable (fun u : radical q =>
        f (g.2⁻¹ * ((m : rationalPoints G) * (u : rationalPoints G)) * g.1)) muU) ∧
      constantTermInd muU (semistandardUnipotentModulus q) f g = 0

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
