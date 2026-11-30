import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardProperOrbitSymmetry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardProperPacketPairing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSynthesisInverse
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceFourierRank

/-! # The wave-packet inputs of VIII.4.1 at the source compact and measures

Four closed statements about the actual semistandard wave packets at one
special-vertex compact `K`, the quotient Haar measures normalized by `K` and
packet data whose compact pictures all use `K`: VI.3.1 (continuity into the
Schwartz space), VI.2.2 (product integrability against cuspidal tests),
VII.2.5 (the Fourier family inverts the synthesis) and VIII.2.2 (the orbit
symmetries of the proper components). -/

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
/-- Waldspurger VI.3.1 at the source compact: every component wave packet
is the restriction of a continuous linear map from the orbit-section space to
the Schwartz space of a closed matrix height. -/
def RationalSourceComponentContinuityStatement : Prop :=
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
    (rs : ∀ p : SemistandardSpectralIndex i, CocharacterPresentation hG p)
    (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
      OrbitPacketData (rs t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)),
    (∀ t, (Q t).compact = K) →
    GlobalSynthesis.ComponentContinuityStatement hG a ha mu d rs hindex Q K hK hPK ρ

set_option maxRecDepth 4096 in
/-- Waldspurger VI.2.2 at the source compact and Haar measure: on every
proper component, the product of a translated cuspidal Schwartz test with the
density-weighted coefficient is integrable on the product of the group and
the orbit. -/
def RationalSourceProperPacketIntegrabilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S) (hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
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
    (rs : ∀ p : SemistandardSpectralIndex i, CocharacterPresentation hG p)
    (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
      OrbitPacketData (rs t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)),
    (∀ t, (Q t).compact = K) →
    GlobalSynthesis.ProperPacketConvolutionIntegrabilityStatement hG hi hν hK hPK ρ
      a ha mu d rs hindex Q (RationalDynamicSource.ambientHaar K hK)

set_option maxRecDepth 4096 in
/-- Waldspurger VII.2.5, second assertion, at the source compact and
measures: for every Weyl section comparison, the Fourier family of the
synthesis of an invariant family is that family. -/
def RationalSourceSynthesisInverseStatement : Prop :=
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
    SynthesisInverse.SynthesisInverseStatement hG a ha mu d hindex C Q hK hPK ρ

set_option maxRecDepth 4096 in
/-- Waldspurger VIII.2.2 at the source compact and measures: on the proper
components, the contragredient, the complex conjugate and every ambient
unitary unramified twist act on the orbits compatibly with the normalized
orbit measure, the formal degree and the density, and the density is real. -/
def RationalSourceProperOrbitSymmetryStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S), IsGenericCocharacter i ν →
  ∀ (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G))),
    IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup →
    WeakExpansion.IsSpecialVertexCompact ν hi K →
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
    (rs : ∀ p : SemistandardSpectralIndex i, CocharacterPresentation hG p)
    (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
      OrbitPacketData (rs t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)),
    (∀ t, (Q t).compact = K) →
    GlobalSynthesis.ProperOrbitSymmetryStatement a ha mu d hindex hG rs Q

/-- The four wave-packet inputs of VIII.4.1 at the source compact and
measures. -/
def RationalSourceSynthesisInputsStatement : Prop :=
  RationalSourceComponentContinuityStatement.{u, uV} ∧
    RationalSourceProperPacketIntegrabilityStatement.{u, uV} ∧
    RationalSourceSynthesisInverseStatement.{u, uV} ∧
    RationalSourceProperOrbitSymmetryStatement.{u, uV}

end Langlands.HarishChandraSchwartz
