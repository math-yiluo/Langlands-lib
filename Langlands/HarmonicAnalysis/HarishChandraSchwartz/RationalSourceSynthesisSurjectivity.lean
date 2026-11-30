import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSynthesisSurjectivity

/-! # Surjectivity of the synthesis at the source compact from the wave-packet inputs -/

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
/-- Waldspurger VIII.1.1 at the source compact and measures: for every
special-vertex compact `K`, the quotient Haar measures normalized by `K`,
every closed matrix height, and all comparison and density data with compact
`K`, the synthesis `κ` from the invariant families to the Schwartz space is
surjective. -/
def RationalSourceSynthesisSurjectivityStatement : Prop :=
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
  ∀ (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
      OrbitPacketData (C.presentation t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2))
    (hsynth : GlobalSynthesis.SchwartzMembershipStatement hG a ha mu d C.presentation hindex Q
      K hK hK hPK ρ)
    (hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν K.toSubgroup)
    (hd : ∀ p, (d p).compact = K) (hQ : ∀ t, (Q t).compact = K),
    FourierInversion.SynthesisSurjectivityStatement hG hi hν hK hPK ρ a ha mu d C hindex Q
      K hK hsynth hspecial hd hQ

/-- The four source wave-packet inputs give Waldspurger VIII.1.1 at the
source compact and measures. -/
def RationalSourceSynthesisSurjectivityReductionStatement : Prop :=
  RationalSourceSynthesisInputsStatement.{u, uV} →
    RationalSourceSynthesisSurjectivityStatement.{u, uV}

end Langlands.HarishChandraSchwartz
