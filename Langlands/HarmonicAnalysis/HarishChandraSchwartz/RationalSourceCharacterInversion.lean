import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceAssociationTransport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCharacterInversion

/-! # Waldspurger VIII.1 (3) at the source compact

The pointwise character inversion formula VIII.1 (3) for every Schwartz
function of every closed matrix height, at one special-vertex compact `K`,
the quotient Haar measures normalized by `K`, the Haar measure of mass one on
`K`, and all comparison and packet data with compact `K`; and the statement
that the four wave-packet inputs of VIII.4.1 and the three transports of
Remarque VII.2.4 imply it. -/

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
/-- Waldspurger VIII.1 (3) at the source compact and measures: for every
special-vertex compact `K`, the quotient Haar measures normalized by `K`,
every closed matrix height, and all comparison and packet data with compact
`K`, every Schwartz function is the sum over association representatives of
the orbit integrals of `μ(ω) d(ω) θ_ω^G(λ(g) ˇf)`. -/
def RationalSourceCharacterInversionStatement : Prop :=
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
    (∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK) →
  ∀ (hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation)
    (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
      (rationalXi hK hPK) (rationalHeight (F := F) ρ))
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
    (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
      OrbitPacketData (C.presentation t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)),
    (∀ p, (d p).compact = K) → (∀ t, (Q t).compact = K) →
    haveI := FourierInversion.sourceAmbientHaar_isMulRightInvariant hG hK
    FourierInversion.CharacterInversionStatement hG hi hν hK hPK ρ hsw a ha mu d hT C hindex Q
      K hK

/-- The four wave-packet inputs of VIII.4.1 and the three transports of
Remarque VII.2.4, all at the source compact and measures, give VIII.1 (3)
there. -/
def RationalSourceCharacterInversionReductionStatement : Prop :=
  RationalSourceSynthesisInputsStatement.{u, uV} →
    RationalSourceAssociationTransportStatement.{u, uV} →
      RationalSourceCharacterInversionStatement.{u, uV}

end Langlands.HarishChandraSchwartz
