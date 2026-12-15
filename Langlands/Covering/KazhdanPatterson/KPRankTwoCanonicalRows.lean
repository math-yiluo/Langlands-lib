import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryRows
import Langlands.Global.AdelicCanonicalL2Smoothing

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.KazhdanPatterson.RankTwoMoments

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration Langlands.TraceFormula
  Langlands.Analysis.OperatorIdeals

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "μ" => canonicalMeasure F G
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Y" => CanonicalQuotient F G
local notation "H" => Lp ℂ 2 μ
local notation "A" => AdelicGroupPoints F G
local notation "dg" => (Measure.haar : Measure A)
local notation "Disc" => discreteSpectrum F G hG
local notation "R" => canonicalIntegratedAction F G hG

include hG in
theorem separable_canonicalL2 : TopologicalSpace.SeparableSpace H := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure μ := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology Y :=
    TopologicalSpace.Quotient.secondCountableTopology (LeftCosetSpace.isOpenQuotientMap_mk Γ).isOpenMap
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- The descended Riesz vectors for point evaluation after adelic convolution. -/
def canonicalRow (f : C_c(A, ℂ)) (y : Y) : H :=
  (exists_canonicalConvolutionKernel hG f).choose y.out

theorem canonicalRow_out (f : C_c(A, ℂ)) (y : Y) (v : H) :
    inner ℂ (canonicalRow hG f y) v = canonicalL2Smoothing f v y.out :=
  ((exists_canonicalConvolutionKernel hG f).choose_spec.2.1 y.out v).2

theorem canonicalRow_mk (f : C_c(A, ℂ)) (x : A) (v : H) :
    inner ℂ (canonicalRow hG f (LeftCosetSpace.mk Γ x)) v = canonicalL2Smoothing f v x := by
  rw [canonicalRow_out]
  exact out_mk_eq (canonicalL2Smoothing_mul f v) x

theorem continuous_canonicalRow (f : C_c(A, ℂ)) : Continuous (canonicalRow hG f) := by
  apply (LeftCosetSpace.isOpenQuotientMap_mk Γ).isQuotientMap.continuous_iff.mpr
  have he : canonicalRow hG f ∘ LeftCosetSpace.mk Γ = (exists_canonicalConvolutionKernel hG f).choose := by
    funext x
    apply ext_inner_right ℂ
    intro v
    rw [Function.comp_apply, canonicalRow_mk]
    exact ((exists_canonicalConvolutionKernel hG f).choose_spec.2.1 x v).2.symm
  rw [he]
  exact (exists_canonicalConvolutionKernel hG f).choose_spec.1

theorem canonicalRow_cutoff (f : C_c(A, ℂ)) (hf : Integrable f dg) {D : Set Y}
    (hD : IsCompact D) : HasCutoffRows (R f hf) (canonicalRow hG f) D := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let := canonicalQuotient_t2Space F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure μ := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology Y :=
    TopologicalSpace.Quotient.secondCountableTopology (LeftCosetSpace.isOpenQuotientMap_mk Γ).isOpenMap
  constructor
  · have hc := continuous_canonicalRow hG f
    obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hc.continuousOn
    exact (memLp_top_of_bound hc.aestronglyMeasurable M
      ((ae_restrict_mem hD.measurableSet).mono hM)).mono_exponent le_top
  · intro v
    have he : R f hf v = canonicalL2IntegratedAction hG f hf v := rfl
    rw [he]
    exact ((canonicalL2IntegratedAction_ae_eq hG f hf v).filter_mono (ae_mono Measure.restrict_le_self)).trans
      (Filter.Eventually.of_forall fun x => (canonicalRow_out hG f x v).symm)

theorem commute_discrete_canonical (f : A → ℂ) (hf : Integrable f dg) :
    Commute (Disc).starProjection (R f hf) := by
  apply ContinuousLinearMap.ext
  intro v
  exact starProjection_canonicalL2IntegratedAction hG (Disc)
    (Langlands.Analysis.discretePart_invariant _ (norm_canonicalL2RightAction hG)) f hf v

/-- The diagonal of a pair of convolutions on a compact part of the canonical quotient
splits into the discrete trace with cutoff and the complementary diagonal. -/
theorem canonicalRow_split (f g : C_c(A, ℂ)) (hf : Integrable f dg) (hg : Integrable g dg)
    {D : Set Y} (hD : IsCompact D) (hmeas : MeasurableSet D)
    (ht : IsTraceClass ((Disc).orthogonalProjectionOnto ∘L
      (R f hf ∘L (R g hg).adjoint) ∘L (Disc).subtypeL)) :
    (∫ x in D, inner ℂ (canonicalRow hG f x) (canonicalRow hG g x) ∂μ) =
      subspaceCutoffTrace Disc ((Disc).orthogonalProjectionOnto ∘L
        (R f hf ∘L (R g hg).adjoint) ∘L (Disc).subtypeL) hmeas +
      continuousDiagonal Disc (canonicalRow hG f) (canonicalRow hG g) D := by
  let := separable_canonicalL2 hG
  refine cutoff_rows_split Disc (canonicalRow_cutoff hG f hf hD) (canonicalRow_cutoff hG g hg hD)
    hmeas (commute_discrete_canonical hG f hf) ?_ ht
  have he := congrArg star (commute_discrete_canonical hG g hg).eq.symm
  rw [star_mul, star_mul, (isSelfAdjoint_starProjection Disc).star_eq] at he
  exact he

end Langlands.KazhdanPatterson.RankTwoMoments
