import Langlands.Covering.KazhdanPatterson.KPTraceWeightedMeasure
import Langlands.Covering.KazhdanPatterson.KPTraceRationalAverage

/-! # Summing the weighted geometric terms over central translates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.BaseChange MeasureTheory Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula
open GeneralLinear (scalar)
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
local notation "C" => twistedCentralizer (MonoidHom.id _)

/-- The orbit spaces for equal centralizers, identified by the identity on representatives. -/
def kpTraceOrbitCongr {S T : Subgroup G} (h : S = T) : LeftQuotient S ≃ₜ LeftQuotient T := by
  subst T
  exact Homeomorph.refl _

omit [IsTopologicalGroup G] in
theorem kpTraceOrbitCongr_mk {S T : Subgroup G} (h : S = T) (x : G) :
    kpTraceOrbitCongr h (Quotient.mk _ x) = Quotient.mk _ x := by subst T; rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem kpTrace_centralizer_mul (z δ : G) (hz : z ∈ Subgroup.center G) : C (z * δ) = C δ := by
  ext x
  rw [twistedCentralizer_id, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, ← mul_assoc, Subgroup.mem_center_iff.mp hz x,
    mul_assoc, mul_assoc, mul_right_inj]

variable [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μG : Measure G}

theorem kpTrace_term_central_mul {z δ γ : G} (hz : z ∈ Subgroup.center G) (hγ : γ = z * δ)
    [CompactSpace (LeftQuotient (Γ.subgroupOf (C δ)))]
    (d : TwistedGeometricMeasures Γ (MonoidHom.id _) γ μG)
    (b : TwistedGeometricMeasures Γ (MonoidHom.id _) δ μG) (f : G → ℂ) :
    d.term f = kpTraceTranslatedOrbital δ (kpTraceWeightedMeasure b) f z := by
  subst γ
  have he := kpTrace_centralizer_mul z δ hz
  let e := kpTraceOrbitCongr he
  have hm := kpTraceWeightedMeasure_map (MonoidHom.id G) isProperMap_id Function.surjective_id
    Γ Γ Function.injective_id.injOn (z * δ) δ he (by rw [he, Subgroup.map_id]) e
    (kpTraceOrbitCongr_mk he) (Measure.map_id (μ := μG)) d b
  unfold kpTraceTranslatedOrbital
  rw [kpTrace_term_eq_integral, ← hm.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    induction y using Quotient.inductionOn with
    | h x =>
      change _ = twistedOrbitFunction _ δ _ (kpTraceOrbitCongr he (Quotient.mk _ x))
      rw [kpTraceOrbitCongr_mk, twistedOrbitFunction_mk, twistedOrbitFunction_mk]
      simp only [MonoidHom.id_apply, ← mul_assoc, Subgroup.mem_center_iff.mp hz x⁻¹]

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "Z" => Subgroup.center G
local notation "Λ" => Γ.subgroupOf (Subgroup.center G)

/-- The weighted geometric term for the full central average is obtained by
summing the terms of a compactly supported test over rational scalars. -/
theorem kpTrace_rational_term_sum (σ : RationalGL K r →* G) (A : Subgroup Kˣ)
    (hr : 0 < r) (hi : Function.Injective σ) (hΓ : σ.range = Γ)
    (hA : ∀ a : Kˣ, a ∈ A ↔ σ (scalar a) ∈ Subgroup.center G)
    (p : G →* Ideles K) (hp : Continuous p)
    (he : ∀ a : Kˣ, p (σ (scalar a)) = diagonalUnits K (a ^ r))
    (ω : Z →* ℂˣ) (hω : Continuous ω) (ht : ∀ z : Z, z.val ∈ Γ → ω z = 1)
    (μ : Measure Z) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {w : Z → ℂ} (hw : kpTraceCutoff Λ w) {f : G → ℂ} (hc : Continuous f) (hf : HasCompactSupport f)
    (x : RationalGL K r) (hδ : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) (σ x)))
    [CompactSpace (LeftQuotient (Γ.subgroupOf (C (σ x))))]
    (b : TwistedGeometricMeasures Γ (MonoidHom.id _) (σ x) μG)
    (v : A → ℂ) (hv : ∀ a : A, ∃ d : TwistedGeometricMeasures Γ (MonoidHom.id _)
      (σ (scalar a.val * x)) μG, v a = d.term (kpTraceCutoffAverage (Z).subtype ω μ w f)) :
    ∑' a, v a = b.term (fun g => ∫ z : Z, f (z.val * g) * (ω z : ℂ) ∂μ) := by
  let := b.rightInvariant
  let := b.orbital_compatible.regular.toIsFiniteMeasureOnCompacts
  have : IsFiniteMeasureOnCompacts (kpTraceWeightedMeasure b) := by
    unfold kpTraceWeightedMeasure
    infer_instance
  rw [kpTrace_term_eq_integral]
  refine Eq.trans (tsum_congr ?_) (kpTrace_rational_average_sum Γ σ A hr hi hΓ hA p hp he
    ω hω ht μ hw hc hf _ hδ (kpTraceWeightedMeasure b)).2
  intro a
  obtain ⟨d, hd⟩ := hv a
  exact hd.trans (kpTrace_term_central_mul ((hA a.val).mp a.property) (map_mul σ _ _) d b _)

end Langlands.KazhdanPatterson
