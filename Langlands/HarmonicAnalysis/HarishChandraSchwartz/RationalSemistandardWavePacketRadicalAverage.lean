import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardGlobalForm
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalSemistandardComparison
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility

/-! # Compact radical truncation of an actual semistandard wave packet -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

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
local notation "act" t:max => SourceForm.smoothAction (Model t) (d t.1) (base t)

/-- The first factor of the ambient smooth action acts on the original orbit sections. -/
abbrev componentFirstAction (t : Theta) : Representation ℂ (rationalPoints G) (Sections t) :=
  (act t).comp (MonoidHom.inl (rationalPoints G) (rationalPoints G))

/-- Restriction along the continuous first-factor inclusion preserves smoothness. -/
theorem componentFirstAction_isSmooth (t : Theta) :
    IsSmooth (componentFirstAction a ha mu d t) := by
  let : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  apply isSmooth_comp _ (continuous_id.prodMk continuous_const)
  exact productInducedSmoothOrbitRepresentation_isSmooth
    (decomposition t.1) (isClosed_radical t.1) (Model t).normCharacters (base t)
    (d t.1).compact (isClosed_parabolic t.1) (d t.1).isCompact (Model t).continuous_normCharacters
    (d t.1).projection_continuous (d t.1).factorization (Model t).unitaryCoordinates.toMulEquiv
    (Model t).unitaryCoordinates_hasLaurent

variable [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (rs t.1) (base t))

set_option hygiene false in
local notation "packet" => GlobalSynthesis.componentPacket hG a ha mu d rs hindex Q

/-- The normalized radical truncation limit of VI.4.1(1)–(2) on the actual
one-orbit packet at a fixed Iwahori level. -/
def RadicalTruncationLimitStatement (t : Theta) : Prop :=
  ∀ (q : SemistandardSpectralIndex i) (H : OpenSubgroup (rationalPoints G))
    (hH : IsCompact (H : Set (rationalPoints G))) (b : levi q) (Ubar : Subgroup (rationalPoints G)),
    IsIwahoriContraction H (radical q) (levi q) Ubar (b : rationalPoints G) →
    ∀ (muU : Measure (radical q)) [muU.IsHaarMeasure] [muU.Regular]
      (v : Sections t) (m : levi q),
      let first := componentFirstAction a ha mu d t
      let hfirst := componentFirstAction_isSmooth a ha mu d t
      ∀ (hv : (act t) (1, (m : rationalPoints G)⁻¹) v ∈ fixedVectors first H.toSubgroup),
        Integrable (fun u : radical q => packet t v ((m : rationalPoints G) * u)) muU →
        let δ := semistandardUnipotentModulus q
        let w : fixedVectors first H.toSubgroup := ⟨(act t) (1, (m : rationalPoints G)⁻¹) v, hv⟩
        Tendsto (fun n : ℕ => ((NNReal.sqrt (δ m) : ℝ) : ℂ) *
          ((((δ b : ℝ≥0) : ℝ) ^ n)⁻¹ •
            ((muU.real {u : radical q | (u : rationalPoints G) ∈ H} : ℂ) *
              packet t (((compressedAction first hfirst H hH (b : rationalPoints G)) ^ n) w).val
                ((b : rationalPoints G) ^ n)⁻¹))) atTop
          (𝓝 (constantTermInd muU δ (packet t v) 1 m))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
