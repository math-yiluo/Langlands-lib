import Langlands.Covering.KazhdanPatterson.KPTraceAveragedTerms
import Langlands.TraceFormula.DivisionAlgebraTraceMatching

/-! # From finite geometric expansions to rational class functions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Langlands.BaseChange MeasureTheory Langlands.Global Langlands.TraceFormula JacquetLanglands

variable {K : Type} [Field K] {r : ℕ} {G : Type*} [Group G] {Γ : Subgroup G}
  {σ : RationalGL K r →* G} (hi : Function.Injective σ) (hΓ : σ.range = Γ)
local notation "C" => ConjClasses (RationalGL K r)

include hi hΓ in
theorem kpTrace_class_eq_iff (x y : RationalGL K r) :
    ConjClasses.mk x = ConjClasses.mk y ↔ IsTwistedConjugate Γ (MonoidHom.id _) (σ x) (σ y) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨σ a⁻¹, hΓ ▸ (show σ a⁻¹ ∈ σ.range from ⟨_, rfl⟩), ?_⟩
    rw [MonoidHom.id_apply, map_mul, map_mul, map_inv, inv_inv]
  · rintro ⟨a, ha, he⟩
    obtain ⟨b, rfl⟩ := (show a ∈ σ.range from hΓ.symm ▸ ha)
    refine ⟨b⁻¹, hi ?_⟩
    rw [inv_inv, map_mul, map_mul, map_inv]
    exact he

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} {m : ℕ} (γ : Fin m → RationalGL K r)
  (d : ∀ j, TwistedGeometricMeasures Γ (MonoidHom.id _) (σ (γ j)) μ) (f : G → ℂ)
  (hd : ∀ j k, IsTwistedConjugate Γ (MonoidHom.id _) (σ (γ j)) (σ (γ k)) → j = k)

/-- Extend the list of weighted terms by zero on unlisted classes. -/
def kpTraceClassSeries : C → ℂ :=
  Function.extend (fun j => ConjClasses.mk (γ j)) (fun j => (d j).term f) 0

include hi hΓ hd in
omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem index_injective : Function.Injective (fun j => ConjClasses.mk (γ j)) :=
  fun j k h => hd j k ((kpTrace_class_eq_iff hi hΓ _ _).mp h)

include hi hΓ hd in
theorem kpTraceClassSeries_hasSum :
    HasSum (kpTraceClassSeries γ d f) (∑ j, (d j).term f) :=
  (hasSum_extend_zero (index_injective hi hΓ γ hd)).mpr (hasSum_fintype _)

theorem kpTraceClassSeries_support {S : Set C}
    (hs : ∀ j, (d j).term f ≠ 0 → ConjClasses.mk (γ j) ∈ S) :
    Function.support (kpTraceClassSeries γ d f) ⊆ S := by
  classical
  intro x hx
  change kpTraceClassSeries γ d f x ≠ 0 at hx
  unfold kpTraceClassSeries at hx
  rw [Function.extend_def] at hx
  split at hx
  · next h => exact (h.choose_spec ▸ hs h.choose hx)
  · exact (hx rfl).elim

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [DiscreteTopology Γ]
  [μ.IsMulLeftInvariant]

include hi hΓ hd in
theorem kpTraceClassSeries_term
    (hcov : ∀ x : RationalGL K r, (∃ g : G, f (g⁻¹ * σ x * g) ≠ 0) →
      ∃ j, IsTwistedConjugate Γ (MonoidHom.id _) (σ (γ j)) (σ x))
    (x : RationalGL K r) (b : TwistedGeometricMeasures Γ (MonoidHom.id _) (σ x) μ) :
    kpTraceClassSeries γ d f (ConjClasses.mk x) = b.term f := by
  by_cases h : ∃ j, ConjClasses.mk (γ j) = ConjClasses.mk x
  · obtain ⟨j, hj⟩ := h
    unfold kpTraceClassSeries
    rw [← hj, (index_injective hi hΓ γ hd).extend_apply]
    exact (d j).term_eq_of_rationalConjugate b ((kpTrace_class_eq_iff hi hΓ _ _).mp hj) f
  · unfold kpTraceClassSeries
    rw [Function.extend_apply' _ _ _ h]
    change 0 = b.term f
    by_contra hn
    obtain ⟨j, hj⟩ := hcov x (b.exists_orbit_ne_zero_of_term_ne_zero f (Ne.symm hn))
    exact h ⟨j, (kpTrace_class_eq_iff hi hΓ _ _).mpr hj⟩

include hi hΓ hd in
theorem kpTraceClassSeries_represents [NumberField K]
    (hcov : ∀ x : RationalGL K r, (∃ g : G, f (g⁻¹ * σ x * g) ≠ 0) →
      ∃ j, IsTwistedConjugate Γ (MonoidHom.id _) (σ (γ j)) (σ x))
    (hmeas : ∀ x : RationalGL K r, IsRegularElliptic x →
      Nonempty (TwistedGeometricMeasures Γ (MonoidHom.id _) (σ x) μ)) :
    kpTraceRepresentsTerms Γ σ μ f (kpTraceClassSeries γ d f) := by
  intro x hx
  obtain ⟨b⟩ := hmeas x hx
  exact ⟨b, kpTraceClassSeries_term hi hΓ γ d f hd hcov x b⟩

end Langlands.KazhdanPatterson
