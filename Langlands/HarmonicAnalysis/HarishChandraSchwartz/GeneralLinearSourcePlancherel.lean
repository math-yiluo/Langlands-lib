import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisIsometry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisSurjectivity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCharacterInversion
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearIntegralCompactStatement
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearPacketCompactStatement
import Langlands.GroupScheme.Rational.GeneralLinearGenericCentralizer
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # The Plancherel theorem of Waldspurger for `GL_n` at the standard integral compact

The general linear group over a nonarchimedean local field, its diagonal
torus, a strictly decreasing reference cocharacter and the open subgroup of
integral points: the compact hypotheses of the source statements hold, and
the conclusions of Théorème VII.2.5, Théorème VIII.1.1 and formula VIII.1 (3)
hold at these data; and the implication from the general statements. -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel
open Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

set_option maxRecDepth 4096 in
/-- Waldspurger VII.2.5, VIII.1.1 and VIII.1 (3) for `GL_n` over a
nonarchimedean local field `F`, with the diagonal torus, a strictly
decreasing reference cocharacter `ν` and the open subgroup `K = GL_n(𝒪_F)`
of integral points: `K` is compact, gives the minimal Iwasawa decomposition,
has the special compact properties and is a special-vertex compact; and for
every closed matrix height, the quotient Haar measures normalized by `K` and
all comparison and density data with compact `K`, the synthesis is an
isometry, the Fourier family inverts it, the Schwartz membership of the wave
packets holds and the synthesis is surjective, and the tempered induction and
`L²` weight premises hold together with the character inversion formula. -/
def GeneralLinearSourcePlancherelStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ)
    (ν : cocharacterLattice
      (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))))
    (hstrict : StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F ν)),
    haveI : LocallyOfFiniteType
        (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
      have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
      inferInstance
    let hG : IsConnectedReductive
        (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)) :=
      isConnectedReductive_generalLinear F (Fin n)
    let i := GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
    let hi : IsMaximalSplitTorus i :=
      GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
    let hν : IsGenericCocharacter i ν :=
      (GroupScheme.GeneralLinear.isGenericCocharacter_diagonalTorus_iff F ν).mpr
        hstrict.injective
  ∀ (K : OpenSubgroup
      (rationalPoints (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)))),
    (K : Subgroup
        (rationalPoints (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)))) =
      (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)).integralPoints →
  ∃ (hK : IsCompact (K : Set
      (rationalPoints (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)))))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    (hspecial : SpecialCompactProperties F i ν K.toSubgroup),
    WeakExpansion.IsSpecialVertexCompact ν hi K ∧
  ∀ (N : ℕ) [Nonempty (Fin N)]
    (ρ : MatrixRepresentation
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)) (Fin N)),
    IsClosedSubgroup ρ →
  ∀ (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    [∀ p, IsAffine (T p).X.left]
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
    [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
    [∀ p, (rationalPoints.map (a p)).range.Normal]
    [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
    [∀ p, (mu p).IsHaarMeasure] [∀ p, (mu p).IsInvInvariant]
    (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
    (hd : ∀ p, (d p).compact = K),
    (∀ p, mu p = (chosenLeviModel p).sourceQuotientHaar (a p) K hK) →
  ∀ (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
      OrbitPacketData (C.presentation t.1)
        (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2))
    (hQ : ∀ t, (Q t).compact = K),
    SynthesisIsometry.SynthesisIsometryStatement hG a ha mu d hindex C Q hK hPK ρ ∧
    SynthesisInverse.SynthesisInverseStatement hG a ha mu d hindex C Q hK hPK ρ ∧
    (∃ hsynth : GlobalSynthesis.SchwartzMembershipStatement hG a ha mu d C.presentation hindex Q
        K hK hK hPK ρ,
      FourierInversion.SynthesisSurjectivityStatement hG hi hν hK hPK ρ a ha mu d C hindex Q
        K hK hsynth hspecial hd hQ) ∧
    ∃ (hT : ∀ (p : SemistandardSpectralIndex i)
        (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
        IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
          ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation
          (mu p) →
        HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
          ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
            A.obj).representation)
      (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
        (rationalXi hK hPK) (rationalHeight (F := F) ρ)),
      haveI := FourierInversion.sourceAmbientHaar_isMulRightInvariant hG hK
      FourierInversion.CharacterInversionStatement hG hi hν hK hPK ρ hsw a ha mu d hT C hindex Q
        K hK

/-- The general statements at the source compact give the statement for
`GL_n`: VI.3.1 (component continuity), the two assertions of VII.2.5, VIII.1.1
and VIII.1 (3). -/
def GeneralLinearSourcePlancherelReductionStatement : Prop :=
  RationalSourceComponentContinuityStatement.{u, uV} →
  RationalSourceSynthesisIsometryStatement.{u, uV} →
  RationalSourceSynthesisInverseStatement.{u, uV} →
  RationalSourceSynthesisSurjectivityStatement.{u, uV} →
  RationalSourceCharacterInversionStatement.{u, uV} →
    GeneralLinearSourcePlancherelStatement.{u, uV}

end Langlands.HarishChandraSchwartz
