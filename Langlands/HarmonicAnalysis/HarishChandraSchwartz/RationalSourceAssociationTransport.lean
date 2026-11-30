import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitIntegralTransport

/-! # The one-orbit transports of Remarque VII.2.4 at the source compact

Three closed statements about the actual normalized comparison of sections
along compact Weyl lifts, at one special-vertex compact `K`, the quotient
Haar measures normalized by `K` and compact pictures that all use `K`: the
comparison preserves the coefficient `E_P^G`, the density `μ` and the
inverse-formal-degree pairing. They are the remaining inputs of the
association formula of Remarque VII.2.4. -/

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
/-- At the source compact and measures, the normalized comparison of
sections along every compact Weyl lift preserves the coefficient `E_P^G` at
corresponding inducing representatives. -/
def RationalSourceCoefficientTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S), IsGenericCocharacter i ν →
  ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G))),
    IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup →
    WeakExpansion.IsSpecialVertexCompact ν hi K →
  ∀ (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
    [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
    [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
    [∀ p, (mu p).IsHaarMeasure]
    (d : ∀ p : SemistandardSpectralIndex i, CompactData p),
    (∀ p, (d p).compact = K) →
    (∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK) →
  ∀ (C : WeylSectionComparisonData.{u, uV} a ha mu d hG),
    C.CoefficientTransportStatement

set_option maxRecDepth 4096 in
/-- At the source compact and measures, the density `μ` built from packet
data with compact `K` takes the same value at corresponding points of the
two orbits related by a compact Weyl lift. -/
def RationalSourceDensityTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S), IsGenericCocharacter i ν →
  ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G))),
    IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup →
    WeakExpansion.IsSpecialVertexCompact ν hi K →
  ∀ (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
    [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
    [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
    [∀ p, (mu p).IsHaarMeasure]
    (d : ∀ p : SemistandardSpectralIndex i, CompactData p),
    (∀ p, (d p).compact = K) →
    (∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK) →
  ∀ (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
      OrbitPacketData (C.presentation t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)),
    (∀ t, (Q t).compact = K) →
    C.DensityTransportStatement Q

set_option maxRecDepth 4096 in
/-- At the source compact and measures, a compact Weyl lift preserves the
formal degree of the orbit and the normalized comparison preserves the
inverse-formal-degree pairing at corresponding inducing representatives. -/
def RationalSourcePairingTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S), IsGenericCocharacter i ν →
  ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G))),
    IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup →
    WeakExpansion.IsSpecialVertexCompact ν hi K →
  ∀ (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
    [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
    [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
    [∀ p, (mu p).IsHaarMeasure] [∀ p, (mu p).IsInvInvariant]
    (d : ∀ p : SemistandardSpectralIndex i, CompactData p),
    (∀ p, (d p).compact = K) →
    (∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK) →
  ∀ (C : WeylSectionComparisonData.{u, uV} a ha mu d hG),
    C.PairingTransportStatement

/-- The three one-orbit transports of Remarque VII.2.4 at the source compact
and measures. -/
def RationalSourceAssociationTransportStatement : Prop :=
  RationalSourceCoefficientTransportStatement.{u, uV} ∧
    RationalSourceDensityTransportStatement.{u, uV} ∧
    RationalSourcePairingTransportStatement.{u, uV}

end Langlands.HarishChandraSchwartz
