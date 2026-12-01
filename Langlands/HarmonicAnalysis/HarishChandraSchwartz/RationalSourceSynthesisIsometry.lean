import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSynthesisIsometry

/-! # The isometry of the synthesis at the source compact

Waldspurger's Théorème VII.2.5, first assertion, at one special-vertex compact
`K`, the Levi quotient Haar measures normalized by `K` and comparison and
packet data whose compact pictures all use `K`; and the implication from the
second assertion of the same theorem (the inverse identity) at the same data. -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

set_option maxRecDepth 4096 in
/-- Waldspurger VII.2.5, first assertion, at the source compact and measures:
for every special-vertex compact `K`, every closed matrix height, the quotient
Haar measures normalized by `K` and all comparison and packet data with
compact `K`, the synthesis `κ` carries the source-normalized Hermitian form on
the invariant families to the integral pairing on `G`. -/
def RationalSourceSynthesisIsometryStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S), IsGenericCocharacter i ν →
  ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup),
    WeakExpansion.IsSpecialVertexCompact ν hi K →
  ∀ (N : ℕ) [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
  ∀ (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    [∀ p, IsAffine (T p).X.left]
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
    [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
    [∀ p, (rationalPoints.map (a p)).range.Normal]
    [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
    [∀ p, (mu p).IsHaarMeasure] [∀ p, (mu p).IsInvInvariant]
    (d : ∀ p : SemistandardSpectralIndex i, CompactData p),
    (∀ p, (d p).compact = K) →
    (∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK) →
  ∀ (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
      OrbitPacketData (C.presentation t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)),
    (∀ t, (Q t).compact = K) →
    SynthesisIsometry.SynthesisIsometryStatement hG a ha mu d hindex C Q hK hPK ρ

/-- The inverse identity of Théorème VII.2.5 at the source compact and
measures gives its isometry at the same data. -/
def RationalSourceSynthesisIsometryReductionStatement : Prop :=
  RationalSourceSynthesisInverseStatement.{u, uV} →
    RationalSourceSynthesisIsometryStatement.{u, uV}

end Langlands.HarishChandraSchwartz
