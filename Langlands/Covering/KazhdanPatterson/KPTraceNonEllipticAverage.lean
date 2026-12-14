import Langlands.Covering.KazhdanPatterson.KPTraceSingularPower
import Langlands.Covering.KazhdanPatterson.KPTraceCentralTermSum
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.TraceFormula.OpenSubgroupOrbitalIntegral

/-! # Local scalar averaging and regular orbital integrals -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.Topology MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula (orbitalIntegral twistedOrbitFunction leftQuotient_secondCountableTopology)
open GeneralLinear (scalar scalarToCenter)
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] {r : ℕ}
local notation "G" => GeneralLinear r F
local notation "Q" => (fun x : G => LeftQuotient (glCentralizer x))

/-- Conjugate on the centralizer quotient, then multiply by a scalar. -/
def kpTraceLocalScalarOrbit (x : G) (p : (Q x) × Fˣ) : G :=
  scalar p.2 * twistedOrbitFunction (MonoidHom.id G) x id p.1

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

theorem kpTraceLocalScalarOrbit_proper (hr : 0 < r) {x : G} (hx : IsRegularSemisimple x) :
    IsProperMap (kpTraceLocalScalarOrbit x) := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  let j : Q x → G := twistedOrbitFunction (MonoidHom.id G) x id
  have hj : IsClosedEmbedding j :=
    (isClosed_regularSemisimpleOrbit x hx).isClosedEmbedding_subtypeVal.comp
      (regularSemisimpleOrbitHomeomorph x hx).isClosedEmbedding
  have hs : Continuous (scalar (n := r) (R := F)) := GeneralLinear.scalarContinuous.continuous
  have hc : Continuous (kpTraceLocalScalarOrbit x) :=
    (hs.comp continuous_snd).mul (hj.continuous.comp continuous_fst)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun {V} hV => ?_⟩
  let B := kpTraceScalarBound {x} V
  have hb : IsCompact B := isCompact_kpTraceScalarBound hr isCompact_singleton hV
  let t (p : Fˣ × G) := (scalar p.1 : G)⁻¹ * p.2
  have ht : Continuous t := (hs.comp continuous_fst).inv.mul continuous_snd
  refine ((hj.isCompact_preimage ((hb.prod hV).image ht)).prod hb).of_isClosed_subset
    (hV.isClosed.preimage hc) ?_
  rintro ⟨q,a⟩ ha
  induction q using Quotient.inductionOn with
  | h g =>
    change scalar a * (g⁻¹ * x * g) ∈ V at ha
    have hB : a ∈ B := kpTraceScalarBound_mem (Set.mem_singleton x) g ha
    refine ⟨⟨(a, scalar a * (g⁻¹ * x * g)), ⟨hB, ha⟩, ?_⟩, hB⟩
    exact inv_mul_cancel_left _ _

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

/-- The order of scalar averaging and regular orbital integration can be exchanged. -/
theorem kpTrace_orbital_glCentralAverage (hr : 0 < r) {x : G} (hx : IsRegularSemisimple x)
    (ν : Measure (Q x)) [IsFiniteMeasureOnCompacts ν]
    (μ : Measure Fˣ) [IsFiniteMeasureOnCompacts μ] (ω : Fˣ →* ℂˣ) (hω : Continuous ω)
    {f : G → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    orbitalIntegral x ν (glCentralAverage μ ω f) =
      ∫ a, orbitalIntegral x ν (fun g => f (scalar a * g)) * (ω a : ℂ) ∂μ := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := leftQuotient_secondCountableTopology (glCentralizer x)
  have := leftQuotient_locallyCompactSpace (glCentralizer x)
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  have : T2Space (Q x) := (regularSemisimpleOrbitHomeomorph x hx).symm.t2Space
  have hp := kpTraceLocalScalarOrbit_proper hr hx
  let I (q : Q x) (a : Fˣ) := f (kpTraceLocalScalarOrbit x (q,a)) * (ω a : ℂ)
  have hi : Continuous (Function.uncurry I) :=
    (hf.comp hp.continuous).mul (Units.continuous_val.comp (hω.comp continuous_snd))
  have hk : HasCompactSupport (Function.uncurry I) := by
    apply HasCompactSupport.of_support_subset_isCompact (hp.isCompact_preimage hfc)
    intro p h
    apply subset_tsupport f
    exact fun h0 => h (mul_eq_zero_of_left h0 _)
  have he := integral_integral_swap (μ := ν) (ν := μ) (f := I)
    (hi.integrable_of_hasCompactSupport hk)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h g => rfl
  · apply integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    unfold I
    rw [integral_mul_const]
    congr 1
    apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h g => rfl

open private orbital_out from Langlands.Covering.KazhdanPatterson.KPTraceSingularPower

set_option maxHeartbeats 600000 in
omit [MeasurableSpace Fˣ] [BorelSpace Fˣ] [CharZero F] in
theorem kpTraceOrbitalZero.scalarTranslate {x : G} {a : Fˣ} {f : G → ℂ}
    (h : kpTraceOrbitalZero (scalar a * x) f) :
    kpTraceOrbitalZero x (fun y => f (scalar a * y)) := by
  intro ν hν hr
  have ha := (scalarToCenter (n := r) a).property
  have e : glCentralizer x = glCentralizer (scalar a * x) := (kpTrace_centralizer_mul _ x ha).symm
  have he := h (transportOrbitalMeasure e ν) (transportOrbitalMeasure_regular e hν)
    (transportOrbitalMeasure_right e hr)
  rw [orbital_out] at he ⊢
  let I := fun (S : Subgroup G) (μ : Measure (LeftQuotient S)) =>
    ∫ z, f ((Quotient.out z)⁻¹ * (scalar a * x) * Quotient.out z) ∂μ
  have hI (S T : Subgroup G) (hst : S = T) (μ : Measure (LeftQuotient S)) :
      I T (transportOrbitalMeasure hst μ) = I S μ := by subst T; rfl
  refine Eq.trans ?_ ((hI _ _ e ν).symm.trans he)
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change scalar a ∈ Subgroup.center G at ha
  rw [← mul_assoc (Quotient.out q)⁻¹, Subgroup.mem_center_iff.mp ha, mul_assoc, mul_assoc, mul_assoc]

theorem HasVanishingNonEllipticOrbitalIntegrals.glCentralAverage (hr : 0 < r)
    (μ : Measure Fˣ) [IsFiniteMeasureOnCompacts μ] (ω : Fˣ →* ℂˣ) (hω : Continuous ω)
    {f : G → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (h : HasVanishingNonEllipticOrbitalIntegrals f) :
    HasVanishingNonEllipticOrbitalIntegrals (glCentralAverage μ ω f) := by
  intro x hx hn ν hν ht
  rw [kpTrace_orbital_glCentralAverage hr hx ν μ ω hω hf hfc]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a => ?_)
  have hne : ¬ IsRegularElliptic (scalar a * x) := by
    intro hell
    have he := isRegularElliptic_center_mul hell (scalarToCenter (n := r) a)⁻¹
    apply hn
    change IsRegularElliptic ((scalar a)⁻¹ * (scalar a * x)) at he
    rwa [inv_mul_cancel_left] at he
  have hz : kpTraceOrbitalZero (scalar a * x) f := h _ (isRegularSemisimple_scalar_mul hx a) hne
  exact mul_eq_zero_of_left (hz.scalarTranslate ν hν ht) _

end Langlands.KazhdanPatterson
