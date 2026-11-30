import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSynthesisInverse
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSourceQuotientHaar
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketDetection
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionTargets

/-! # Waldspurger VII.2.1 and VII.2.3 at the source compact

Two closed statements about the Fourier transforms of the actual semistandard
wave packets at one special-vertex compact `K`, the quotient Haar measures of
the Levi subgroups normalized by `K`, and packet data whose compact pictures
all use `K`: Proposition VII.2.1 for the components of an invariant family,
and Corollaire VII.2.3 (vanishing at nonconjugate Levi subgroups). The module
states them and proves neither. -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel
open Langlands.Plancherel.WaldspurgerSourceNormalization (IsSourceCompactAt)

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.WavePacketPairing

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

set_option maxRecDepth 4096 in
/-- Waldspurger VII.2.1 at the source compact, for the components of an
invariant family: for every Weyl section comparison `C`, every `C`-invariant
finite-support smooth family `ψ`, every full index `t = (P, O)` and every orbit
`O'` of the Levi `M` of `P`, the Fourier family of the Schwartz packet
`f_{ψ[O, P]}` at `(O', P)` is `γ(G|M) c(G|M)²` times the sum, over the classes
`s ∈ W(G|M)` with `s O = O'`, of `ψ[O', P]`. By the invariance of `ψ` (VI.3),
`ψ[O', P]` is the summand `c°_{P|P}(s, s⁻¹ω') ψ[O, P]_{s⁻¹ω'}` of the source. -/
def RationalSourceInvariantFourierWeylSumStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S) (hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup),
    WeakExpansion.IsSpecialVertexCompact ν hi K → IsSourceCompactAt i K.toSubgroup →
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
  ∀ (hmem : ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ)
    (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
      (rationalXi hK hPK) (rationalHeight (F := F) ρ))
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation)
    (ψ : rationalSemistandardThetaInvariantSections C)
    (t : RationalSemistandardTheta.{u, uV} a ha mu)
    (O : OrbitClass (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)),
    let t' : RationalSemistandardTheta.{u, uV} a ha mu := ⟨t.1, O⟩
    letI := hG.finite_relativeWeylGroup i hi
    (letI := SynthesisInverse.sourceHaar_isMulRightInvariant hG hK;
      rationalSemistandardFourierFamily hG hi hν hK hPK ρ hsw a ha mu d hdelta hT
        (schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK ρ hmem t
          (rationalSemistandardThetaComponent a ha mu d t ψ.val)) t') =
      (sourceWeylScale hG C.presentation hK t.1 : ℂ) •
        orbitWeylSum a ha mu t t' (C.centralizer_le t.1) (fun _ => ψ.val.val t')

set_option maxRecDepth 4096 in
/-- Waldspurger VII.2.3 at the source compact: for all cocharacter
presentations and density data with compact `K` whose density is nonnegative
and positive on a dense set, the Fourier family of every Schwartz packet
`f_ψ`, `ψ ∈ C^∞(O, P)`, vanishes at every full index whose Levi is not
conjugate to the Levi of `P`. -/
def RationalSourceComponentVanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S) (hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup),
    WeakExpansion.IsSpecialVertexCompact ν hi K → IsSourceCompactAt i K.toSubgroup →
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
    GlobalForm.DensityNonnegative hG a ha mu rs Q →
    GlobalForm.DensityPositiveDense hG a ha mu rs Q →
  ∀ (hmem : ComponentSchwartzMembershipStatement hG a ha mu d rs hindex Q hK hPK ρ)
    (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
      (rationalXi hK hPK) (rationalHeight (F := F) ρ))
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation),
    ComponentVanishingStatement hG a ha mu d rs hindex Q hK hPK ρ hi hν hsw hdelta hT hmem

end Langlands.HarishChandraSchwartz
