import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketRadicalAverage
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WavePacketRadicalAverage
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WavePacketRadicalExhaustion
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSynthesisTranslation

/-! # Compact radical truncation of an actual semistandard wave packet -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open Langlands.Jacquet

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} (hG : IsConnectedReductive G)
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
  [∀ p, (mu p).IsHaarMeasure]
  (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
  (rs : ∀ p : SemistandardSpectralIndex i, CocharacterPresentation hG p)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d
set_option hygiene false in
local notation "Model" t:max => chosenLeviModel t.1
set_option hygiene false in
local notation "base" t:max => orbitRepresentative (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "sq" t:max => orbitRepresentative_isSquareIntegrable
  (Model t) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "center" t:max => (Model t).splitCenter (a t.1)
set_option hygiene false in
local notation "central" t:max => (Model t).splitCenter_le_center (a t.1) (ha t.1)
set_option hygiene false in
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (base t)
set_option hygiene false in
local notation "coef" t:max => SourcePacket.coefficientMap hG (Model t) (rs t.1) (d t.1)
  (base t) (center t) (central t) (mu t.1) (sq t)

/-- Translation of the actual section gives the translated coefficient on each
orbit point. -/
theorem componentCoefficient_smoothAction (t : Theta) (g : rationalPoints G × rationalPoints G)
    (v : Sections t) (omega : GlobalForm.OrbitPoint a ha mu t) (x : rationalPoints G) :
    (coef t) ((act t) g v) omega x = (coef t) v omega (g.2⁻¹ * x * g.1) := by
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  exact unitaryOrbitCoefficientMap_action (decomposition t.1) (isClosed_radical t.1)
    (isClosed_parabolic t.1) (d t.1).compact (d t.1).isCompact (d t.1).factorization
    (ambient_modularCharacter hG) (parabolic_modularCharacter hG (Model t) (rs t.1) (d t.1))
    (Model t).normCharacters (base t) (Model t).continuous_normCharacters
    (d t.1).projection_continuous (center t) (central t) (mu t.1) (sq t)
    (Model t).unitaryCoordinates.toMulEquiv (Model t).unitaryCoordinates_hasLaurent g v omega x


variable [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (rs t.1) (base t))

set_option hygiene false in
local notation "packet" => GlobalSynthesis.componentPacket hG a ha mu d rs hindex Q
section FiniteTruncation

variable (t : Theta) {q : SemistandardSpectralIndex i} {H : OpenSubgroup (rationalPoints G)}
  (hH : IsCompact (H : Set (rationalPoints G))) {b : levi q} {Ubar : Subgroup (rationalPoints G)}
  (hb : IsIwahoriContraction H (radical q) (levi q) Ubar (b : rationalPoints G))
  (muU : Measure (radical q)) [muU.IsHaarMeasure]

set_option hygiene false in
local notation "first" => componentFirstAction a ha mu d t
set_option hygiene false in
local notation "hfirst" => componentFirstAction_isSmooth a ha mu d t

include hb in
/-- The actual truncated integral is the radical trace mass times the packet of
an element of the same compact-fixed section space. -/
theorem integral_componentPacket_radicalTrace_pow_eq (n : ℕ)
    (v : fixedVectors first H.toSubgroup) (x : rationalPoints G) :
    (∫ u in {u : radical q | (u : rationalPoints G) ∈ H},
      packet t v.val (x * ((u : rationalPoints G) * (b : rationalPoints G) ^ n)) ∂muU) =
    (muU.real {u : radical q | (u : rationalPoints G) ∈ H} : ℂ) *
      packet t (((compressedAction first hfirst H hH (b : rationalPoints G)) ^ n) v).val x := by
  let : LocallyCompactSpace (radical q) := (isClosed_radical q).locallyCompactSpace
  let L : Sections t →ₗ[ℂ] ℂ := (LinearMap.proj x).comp (packet t)
  have h := integral_radicalTrace_mul_pow_eq first hfirst (isClosed_radical q) hH hb muU n v L
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)) h
  change packet t v.val (x * ((u : rationalPoints G) * (b : rationalPoints G) ^ n)) =
    packet t ((act t) (((u : rationalPoints G) * (b : rationalPoints G) ^ n), 1) v.val) x
  rw [GlobalSynthesis.componentPacket_translate]
  simp only [inv_one, one_mul]

end FiniteTruncation

/-- The finite trace average and the exhausted radical integral give the
limit on the original packet at the original Haar scale. -/
theorem rationalSemistandardWavePacketRadicalLimit (t : Theta) :
    RadicalTruncationLimitStatement hG a ha mu d rs hindex Q t := by
  intro q H hH b Ubar hb muU hHaar hRegular v m first hfirst hv hint
  let hMU := semistandardLeviPoints_le_normalizer_radicalPoints q
  let δ := semistandardUnipotentModulus q
  let w : fixedVectors first H.toSubgroup := ⟨(act t) (1, (m : rationalPoints G)⁻¹) v, hv⟩
  have hlim := tendsto_radicalIntegral_of_iwahoriContraction (isClosed_semistandardRadicalPoints q)
    hMU b hb muU hint
  have hscaled := (tendsto_const_nhds (x := ((NNReal.sqrt (δ m) : ℝ) : ℂ))).mul hlim
  simp only [constantTermInd, Prod.fst_one, Prod.snd_one, translate_one_one, constantTerm]
  refine hscaled.congr' (Filter.Eventually.of_forall fun n => ?_)
  have heq := integral_componentPacket_radicalTrace_pow_eq hG a ha mu d rs hindex Q t
    hH hb muU n w ((b : rationalPoints G) ^ n)⁻¹
  refine congrArg (fun z : ℂ => ((NNReal.sqrt (δ m) : ℝ) : ℂ) *
    ((((δ b : ℝ≥0) : ℝ) ^ n)⁻¹ • z)) (Eq.trans ?_ heq)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change packet t v ((m : rationalPoints G) *
    (HaarModulus.normalizerConj (radical q) (Subgroup.inclusion hMU (b ^ n)⁻¹) u :
      rationalPoints G)) =
    packet t ((act t) (1, (m : rationalPoints G)⁻¹) v)
      (((b : rationalPoints G) ^ n)⁻¹ * ((u : rationalPoints G) * (b : rationalPoints G) ^ n))
  rw [GlobalSynthesis.componentPacket_translate, HaarModulus.normalizerConj_apply]
  simp only [Subgroup.coe_inclusion, Subgroup.coe_inv, Subgroup.coe_pow, inv_inv, mul_one, mul_assoc]

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
