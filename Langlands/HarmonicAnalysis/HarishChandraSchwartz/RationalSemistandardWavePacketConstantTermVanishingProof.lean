import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketConstantTermVanishing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketCompressionDecay
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardRadicalConvergence
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketRadicalAverageProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetExponentGapProof

/-! # Vanishing of the lower nonconjugate constant term of a wave packet -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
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

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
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
set_option hygiene false in
local notation "packet" => GlobalSynthesis.componentPacket hG a ha mu d rs hindex Q

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- Waldspurger VI.4.1(i) for the actual semistandard wave packets, from the
exponent gap and the normalized radical truncation limit. -/
theorem nonconjugateConstantTermVanishing_of_radicalLimit
    (hgap : InducedJacquetExponentGapStatement.{u, uV} (F := F) (G := G) (i := i))
    (hlim : ∀ t : Theta, RadicalTruncationLimitStatement hG a ha mu d rs hindex Q t) :
    NonconjugateConstantTermVanishingStatement hK hPK ρ hG hi a ha mu d rs hindex Q := by
  intro hν hρc _hspecial _hcompat _hhaar hmem t v q hrank hnc f muU g
  have hintf : ∀ x y : rationalPoints G,
      Integrable (fun u : radical q => f (x * (u : rationalPoints G) * y)) muU :=
    fun x y => integrable_semistandard_radical hG hi hν hK hPK hρc f q muU x y
  refine ⟨fun m => ?_, ?_⟩
  · have hm := hintf (g.2⁻¹ * (m : rationalPoints G)) g.1
    simpa only [mul_assoc] using hm
  · funext m
    have htr : translate g.1 g.2 (⇑f) = packet t ((act t) g v) := by
      funext x
      rw [translate_apply, GlobalSynthesis.componentPacket_translate a ha mu d hG rs hindex Q t g v x]
      rfl
    have hint' : Integrable (fun u : radical q =>
        packet t ((act t) g v) ((m : rationalPoints G) * (u : rationalPoints G))) muU := by
      have hm := hintf (g.2⁻¹ * (m : rationalPoints G)) g.1
      refine hm.congr (Filter.Eventually.of_forall fun u => ?_)
      have e1 : g.2⁻¹ * (m : rationalPoints G) * (u : rationalPoints G) * g.1 =
          g.2⁻¹ * ((m : rationalPoints G) * (u : rationalPoints G)) * g.1 := by
        simp only [mul_assoc]
      exact (congrArg (fun x => packet t v x) e1).trans
        (GlobalSynthesis.componentPacket_translate a ha mu d hG rs hindex Q t g v _).symm
    have h0 := constantTermInd_one_eq_zero_of_radicalLimit hG a ha mu d rs hindex Q hgap hi t
      (hlim t) q (rs q) hrank hnc muU ((act t) g v) m hint'
    have h1 : translate ((1 : rationalPoints G × rationalPoints G).1)
        ((1 : rationalPoints G × rationalPoints G).2) (packet t ((act t) g v)) =
        packet t ((act t) g v) := by
      funext x
      simp [translate_apply]
    change constantTerm muU (semistandardUnipotentModulus q) (translate g.1 g.2 (⇑f)) m = 0
    rw [htr, ← h1]
    exact h0

/-- Waldspurger VI.4.1(i) for the actual semistandard wave packets, from the
exponent gap alone: the normalized radical truncation limit is
`rationalSemistandardWavePacketRadicalLimit`. -/
theorem nonconjugateConstantTermVanishing_of_exponentGap
    (hgap : InducedJacquetExponentGapStatement.{u, uV} (F := F) (G := G) (i := i)) :
    NonconjugateConstantTermVanishingStatement hK hPK ρ hG hi a ha mu d rs hindex Q :=
  nonconjugateConstantTermVanishing_of_radicalLimit hK hPK ρ hG hi a ha mu d rs hindex Q hgap
    (fun t => rationalSemistandardWavePacketRadicalLimit hG a ha mu d rs hindex Q t)

/-- **Waldspurger VI.4.1(i) for the actual semistandard wave packets.** The lower
nonconjugate constant terms of every translate of an actual wave packet vanish. The
exponent gap is `inducedJacquetExponentGap`. -/
theorem nonconjugateConstantTermVanishing :
    NonconjugateConstantTermVanishingStatement hK hPK ρ hG hi a ha mu d rs hindex Q :=
  nonconjugateConstantTermVanishing_of_exponentGap hK hPK ρ hG hi a ha mu d rs hindex Q
    (inducedJacquetExponentGap (F := F) (G := G) (i := i))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
