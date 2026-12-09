import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTermConvergence
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTermTranslation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegral

/-! # Reduction of the common-Levi constant term to the pair of identities -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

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
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "packet" => GlobalSynthesis.componentPacket hG a ha mu d C.presentation hindex Q

/-- The identity of Waldspurger VI.4.1(ii) at the pair of identities, for every
smooth coherent section, under the hypotheses of `CommonLeviConstantTermStatement`. -/
def CommonLeviConstantTermAtOne : Prop :=
  IsGenericCocharacter i ν → IsClosedSubgroup ρ → WeakExpansion.IsSpecialVertexCompact ν hi K →
  SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := K) →
  (∀ p, SourceLeviQuotientHaar a mu (K := K) p) →
  ComponentSchwartzMembershipStatement hG a ha mu d C.presentation hindex Q hK hPK ρ →
  ∀ (t : Theta) (q : SemistandardSpectralIndex i),
    q.levi = t.1.levi → LeviNormalizationMatches hG a ha mu C.presentation t (C.normalization t) →
    letI := hG.finite_relativeWeylGroup i hi
    let W := SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi (C.centralizer_le t.1)
    ∀ (lift : W → C.Lift t q),
      (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
      ∀ (s : Sections t) (m : levi q),
        constantTermInd (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q))
            (semistandardUnipotentModulus q) (packet t s) 1 m =
          sourceWeylScale hG C.presentation hK t.1 •
            ∫ ω, semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
              (fun w => constantTermWeylOrbit C (lift w) s ω 1 m)
              ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t

/-- Waldspurger VI.4.1(ii) follows from its case at the pair of identities: the
radical integrals and the orbit integrands are integrable, and translating the
section moves the identity from the pair of identities to any pair of arguments. -/
theorem commonLeviConstantTermStatement_of_atOne
    (hOne : CommonLeviConstantTermAtOne C hindex Q hK hPK ρ hi) :
    CommonLeviConstantTermStatement C hindex Q hK hPK ρ hi := by
  intro hν hρ hspecial hsource hquot hmem t v q hq hN _ lift hlift _ _ _ g m
  let this := hG.finite_relativeWeylGroup i hi
  refine ⟨?_, ?_, ?_⟩
  · have h := integrable_semistandard_radical hG hi hν hK hPK hρ
      (schwartzPacket hG a ha mu d C.presentation hindex Q hK hPK ρ hmem t v) q
      (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q))
      (g.2⁻¹ * (m : rationalPoints G)) g.1
    simpa only [mul_assoc] using h
  · intro w
    exact integrable_constantTermWeylOrbit C (lift w) v g m hindex
  · exact commonLeviConstantTerm_of_atOne C g v hindex Q
      (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q))
      (sourceWeylScale hG C.presentation hK t.1) lift
      (hOne hν hρ hspecial hsource hquot hmem t q hq hN lift hlift) m

/-- The identity at the pair of identities follows from the two halves of the weak-term
computation: the constant term is the integral of the weak integrand over the radical, and that
integral is the scaled Weyl sum. The unit `τ` with `τⁿ → 0` exists in every nonarchimedean local
field. -/
theorem commonLeviConstantTermAtOne_of_weakIntegral
    (hα : CommonLeviWeakIntegralStatement C hindex Q hK hPK ρ hi)
    (hβ : CommonLeviWeakIntegralIdentityStatement C hindex Q hK hPK ρ hi) :
    CommonLeviConstantTermAtOne C hindex Q hK hPK ρ hi := by
  intro hν hρ hspecial hsource hquot hmem t q hq hN _ lift hlift s m
  obtain ⟨τ, hτ⟩ :=
    Langlands.BruhatTits.DynamicUnipotentContainment.exists_unit_tendsto_pow_zero (F := F)
  obtain ⟨hint, hCT⟩ := hα hν hρ hspecial hsource hquot hmem τ hτ t q hq s m
  exact hCT.trans (hβ hν hρ hspecial hsource hquot hmem τ hτ t q hq hN lift hlift s m hint)

/-- Waldspurger VI.4.1(ii) from the two halves of the weak-term computation. -/
theorem commonLeviConstantTermStatement_of_weakIntegral
    (hα : CommonLeviWeakIntegralStatement C hindex Q hK hPK ρ hi)
    (hβ : CommonLeviWeakIntegralIdentityStatement C hindex Q hK hPK ρ hi) :
    CommonLeviConstantTermStatement C hindex Q hK hPK ρ hi :=
  commonLeviConstantTermStatement_of_atOne C hindex Q hK hPK ρ hi
    (commonLeviConstantTermAtOne_of_weakIntegral C hindex Q hK hPK ρ hi hα hβ)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
