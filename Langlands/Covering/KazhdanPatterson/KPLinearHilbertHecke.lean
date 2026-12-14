import Langlands.Covering.KazhdanPatterson.KPLinearHeckeAction
import Langlands.Covering.KazhdanPatterson.KPSphericalWordTests
import Langlands.TraceFormula.IsotypicHeckeFactorization
import Langlands.Representation.Smooth.SmallRealizationProof

/-! # Outside Hecke weights on a Hilbert realization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Global Automorphic CompletionPadic Analysis Analysis.OperatorIdeals
open Langlands.Unramified Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula
open Langlands.TraceFormula.RestrictedTensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : Type*} [Group H] (π : H →* (E →L[ℂ] E)) (hn : ∀ a x, ‖π a x‖ = ‖x‖)

section Local

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure] (ι : G →* H) (hc : ∀ x, Continuous fun g => π (ι g) x)
  (L : OpenSubgroup G) (hL : IsCompact (L : Set G))
  {U : Type*} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G U} (hρ : IsSmooth ρ)
  (hs : OccurrencesSeparate π ι ρ)

local notation "Y" => heckeOperator μ π ι hn hc
local notation "TF" => Hecke.HeckeAlgebra.toTestFunction μ
local notation "CF" => Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ L hL
local notation "eL" => Hecke.HeckeAlgebra.normalizedIndicator μ L hL

include hρ hs in
private theorem hilbert_fixed_ne_bot (hnz : Y (TF eL) ≠ 0) :
    fixedVectors ρ L.toSubgroup ≠ ⊥ := by
  intro hbot
  apply hnz
  apply hs
  intro J hJ x
  have hz : Hecke.heckeAction μ ρ hρ eL x = 0 :=
    hbot.le (Hecke.heckeAction_normalizedIndicator_mem μ ρ hρ L hL x)
  have he : Y (TF eL) (J x) = J (Hecke.heckeAction μ ρ hρ eL x) :=
    heckeOperator_occurrence μ π ι hn hc hρ hJ (TF eL) x
  rw [he, hz, map_zero]
  rfl

include hs in
private theorem hilbert_scalar (f : Hecke.HeckeAlgebra.Corner μ L hL) (c : ℂ)
    (hf : ∀ x ∈ fixedVectors ρ L.toSubgroup, Hecke.heckeAction μ ρ hρ (CF f) x = c • x) :
    Y (TF (CF f)) = c • Y (TF eL) := by
  apply hs
  intro J hJ x
  have he (a : Hecke.HeckeAlgebra μ) : Y (TF a) (J x) = J (Hecke.heckeAction μ ρ hρ a x) :=
    heckeOperator_occurrence μ π ι hn hc hρ hJ (TF a) x
  have hm : CF f * eL = CF f := Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant
    μ L hL _ (fun k a => Hecke.HeckeAlgebra.Corner.rightInvariant μ L hL f k a)
  rw [smul_apply, he, he, ← hm, map_mul, Module.End.mul_apply,
    hf _ (Hecke.heckeAction_normalizedIndicator_mem μ ρ hρ L hL x), map_smul]

private theorem hilbert_unit (x : E) (hx : ∀ g ∈ L, π (ι g) x = x) :
    Y (TF eL) x = x := by
  change (∫ g, eL g • π (ι g) x ∂μ) = x
  have he : (fun g => eL g • π (ι g) x) = (L : Set G).indicator
      (fun _ => (μ.real (L : Set G) : ℂ)⁻¹ • x) := by
    funext g
    rw [Hecke.HeckeAlgebra.normalizedIndicator_apply]
    by_cases h : g ∈ (L : Set G)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hx g h, mul_one]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero, zero_smul]
  rw [he, integral_indicator_const _ L.isOpen.measurableSet, ← smul_assoc, Complex.real_smul,
    mul_inv_cancel₀ (Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero μ L hL), one_smul]

end Local

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {V : Finset (FinitePlace K)}

private theorem kpLinearSupport_of_spherical (S : CuspidalOperatorRealization K r)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (h : ∀ w : {v // v ∉ V}, fixedVectors (S.realization.localRepresentation w.val)
      (sphericalSubgroup (padicField w.val) r) ≠ ⊥) :
    KPLinearSupport r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) := by
  apply kpLinearSupport_of_fixed hS
  intro v hv
  rw [FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r]
  exact h ⟨v, hv⟩

attribute [local instance]
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

local instance (v : FinitePlace K) : SecondCountableTopology (FiniteLocalGL K (r + 1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r + 1)

local instance (v : FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) r

variable (ι : ∀ w : {v // v ∉ V}, FiniteLocalGL K (r + 1) w.val →* H)
  (hc : ∀ w : {v // v ∉ V}, ∀ x, Continuous fun g => π (ι w g) x)

/-- The integrated action of one outside spherical test on the Hilbert space. -/
def kpLinearHilbertHecke (w : {v // v ∉ V})
    (f : SphericalHeckeAlgebra (padicField w.val) r) : E →L[ℂ] E :=
  heckeOperator (sphericalHaar (padicField w.val) r) π (ι w) hn (hc w)
    (Hecke.HeckeAlgebra.toTestFunction _ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra
      (sphericalHaar (padicField w.val) r) (sphericalOpenSubgroup (padicField w.val) r)
      (sphericalOpenSubgroup_isCompact (padicField w.val) r) f))

variable (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
  (hs : ∀ w : {v // v ∉ V}, OccurrencesSeparate π (ι w) (S.realization.localRepresentation w.val))
  (T : E →L[ℂ] E)

variable (hT : ∀ w : {v // v ∉ V}, kpLinearHilbertHecke π hn ι hc w 1 * T = T)

private theorem prod_mul_scalar {I : Type} (R : Finset I) (Y : I → E →L[ℂ] E)
    (Z : E →L[ℂ] E) (c : I → ℂ) (h : ∀ i, Y i * Z = c i • Z) :
    operatorTrace ((R.toList.map Y).prod * Z) = operatorTrace Z * ∏ i ∈ R, c i := by
  have he (l : List I) : (l.map Y).prod * Z = (l.map c).prod • Z := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, h, smul_smul,
        List.map_cons, List.prod_cons, mul_comm (c i)]
  rw [he, operatorTrace_smul_any, Finset.prod_map_toList, mul_comm]

omit [CompactSpace (AdeleQuotient K)] in
/-- The normalized spherical unit acts as the identity on a fixed range. -/
theorem kpLinearHilbertHecke_one_mul (w : {v // v ∉ V})
    (hfix : ∀ x, ∀ g ∈ sphericalSubgroup (padicField w.val) r, π (ι w g) (T x) = T x) :
    kpLinearHilbertHecke π hn ι hc w 1 * T = T := by
  unfold kpLinearHilbertHecke
  rw [Hecke.HeckeAlgebra.Corner.toHeckeAlgebra_one]
  apply ContinuousLinearMap.ext
  intro x
  exact hilbert_unit π hn (sphericalHaar (padicField w.val) r) (ι w) (hc w)
    (sphericalOpenSubgroup (padicField w.val) r) (sphericalOpenSubgroup_isCompact (padicField w.val) r)
    (T x) (hfix x)

include hs hT hS

set_option maxHeartbeats 1500000 in
/-- A nonzero Hilbert operator absorbing the outside spherical units forces support. -/
theorem kpLinearSupport_of_hilbert (hne : T ≠ 0) :
    KPLinearSupport r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) := by
  have hh (w : {v // v ∉ V}) : fixedVectors (S.realization.localRepresentation w.val)
      (sphericalOpenSubgroup (padicField w.val) r).toSubgroup ≠ ⊥ := by
    have hz : kpLinearHilbertHecke π hn ι hc w 1 ≠ 0 := fun h => hne (by rw [← hT w, h, zero_mul])
    unfold kpLinearHilbertHecke at hz
    rw [Hecke.HeckeAlgebra.Corner.toHeckeAlgebra_one] at hz
    exact hilbert_fixed_ne_bot π hn (sphericalHaar (padicField w.val) r) (ι w) (hc w)
      (sphericalOpenSubgroup (padicField w.val) r) (sphericalOpenSubgroup_isCompact (padicField w.val) r)
      (S.realization.localRepresentation_isSmooth_canonical w.val) (hs w) hz
  exact kpLinearSupport_of_spherical S hS hh

set_option maxHeartbeats 2000000 in
/-- Spherical weights for operators on the Hilbert realization. -/
theorem kpLinearHilbertHecke_mul (w : {v // v ∉ V})
    (f : SphericalHeckeAlgebra (padicField w.val) r)
    {χ : SphericalHeckeAlgebra (padicField w.val) r →ₐ[ℂ] ℂ}
    (hχ : IsSatakeCharacter (padicField w.val) r
      (kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w) χ) :
    kpLinearHilbertHecke π hn ι hc w f * T = χ f • T := by
  by_cases hz : T = 0
  · simp [hz]
  have h := kpLinearSupport_of_hilbert π hn ι hc S hS hs T hT hz
  have he : kpLinearHilbertHecke π hn ι hc w f = χ f • kpLinearHilbertHecke π hn ι hc w 1 := by
    unfold kpLinearHilbertHecke
    rw [Hecke.HeckeAlgebra.Corner.toHeckeAlgebra_one]
    exact hilbert_scalar π hn (sphericalHaar (padicField w.val) r) (ι w) (hc w)
      (sphericalOpenSubgroup (padicField w.val) r) (sphericalOpenSubgroup_isCompact (padicField w.val) r)
      (S.realization.localRepresentation_isSmooth_canonical w.val) (hs w) f (χ f)
      (kpLinearHeckeAction_apply S hS h w hχ f)
  rw [he, smul_mul_assoc, hT]

/-- The trace of the ordered finite product on one summand has the outside weights
of the simultaneous spherical comparison. -/
theorem kpLinearHilbertHecke_trace (R : Finset {v // v ∉ V})
    (f : ∀ w : {v // v ∉ V}, SphericalHeckeAlgebra (padicField w.val) r) :
    operatorTrace ((R.toList.map (fun w : {v // v ∉ V} =>
      kpLinearHilbertHecke π hn ι hc w (f w))).prod * T) =
      operatorTrace T * ∏ w ∈ R, kpSatakeEvaluation (padicField w.val)
        (kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w) (f w) :=
  prod_mul_scalar R (fun w => kpLinearHilbertHecke π hn ι hc w (f w)) T
    (fun w => kpSatakeEvaluation (padicField w.val)
      (kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w) (f w))
    (fun w => kpLinearHilbertHecke_mul π hn ι hc S hS hs T hT w (f w)
      (kpSatakeEvaluation_spec (padicField w.val) _))

end Langlands.KazhdanPatterson
