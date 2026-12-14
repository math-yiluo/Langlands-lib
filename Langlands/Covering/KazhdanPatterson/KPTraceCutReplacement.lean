import Langlands.Covering.KazhdanPatterson.KPTraceCoverCutTrace
import Langlands.BaseChange.TraceVanishingOfOrbitalIntegrals

/-! # Elliptic replacement preserving the traces on both groups -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange TraceFormula HarmonicAnalysis
open JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {r n : ℕ}
local notation "G" => GeneralLinear r F

/-- The nonelliptic part of the linear test has vanishing character traces. -/
theorem kpTrace_linear_character_ellipticCut :
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (f : SchwartzBruhat G)
      (hf : ∀ g, ¬ IsRegularSemisimple g → f g = 0),
      HasVanishingNonEllipticOrbitalIntegrals f →
      ∀ (W : Type*) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ G W) (hπ : IsAdmissible π), π.IsIrreducible →
        Character.distribution μ π hπ (kpTraceEllipticCut id continuous_id f hf) =
          Character.distribution μ π hπ f := by
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ _ f hf hv W _ _ π hπ hi
  symm
  rw [← sub_eq_zero, ← map_sub]
  apply traceVanishingOfOrbitalIntegrals F r μ W π hπ hi
  intro y hy μC _ _ ν hν
  let b : ℂ := if IsRegularElliptic y then 0 else 1
  have he : twistedOrbitFunction (MonoidHom.id G) y
      (⇑(f - kpTraceEllipticCut id continuous_id f hf)) =
      fun q => b * twistedOrbitFunction (MonoidHom.id G) y f q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      let z := x⁻¹ * y * x
      change f z - kpTraceEllipticCut id continuous_id f hf z = b * f z
      rw [kpTraceEllipticCut_apply, id_eq, BaseChange.isRegularElliptic_conj_iff]
      by_cases h : IsRegularElliptic y <;> simp [h, b]
  rw [orbitalIntegral, twistedOrbitalIntegral, he, integral_const_mul]
  by_cases hel : IsRegularElliptic y
  · simp [b, hel]
  · exact mul_eq_zero_of_right _ (hv y hy hel ν hν.regular hν.right_invariant)

variable [NeZero n] {hn : (n : F) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
local notation "σ" => K.pointwiseMul (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension σ

omit [CharZero F] [NeZero n] in
/-- At the second auxiliary place, both tests are supported over regular elliptic elements. -/
def KPComparisonPair.HasEllipticSupport [MeasurableSpace G] [MeasurableSpace Fˣ]
    [TopologicalSpace E] [MeasurableSpace E] {μZ : Measure Fˣ} {νZ : Measure (Subgroup.center E)}
    {ω : Fˣ →* ℂˣ} {P Q : Prop} (d : KPComparisonPair hn K H c ε μZ νZ ω P Q) : Prop :=
  Q → (∀ x, d.f x ≠ 0 → IsRegularElliptic x) ∧
    ∀ x, d.ft x ≠ 0 → IsRegularElliptic (projection σ x)

set_option maxHeartbeats 600000 in
/-- A comparison pair can be replaced at the second auxiliary place by an elliptically
supported pair without changing any linear irreducible or genuine covering trace.
Away from this place the original pair suffices. -/
theorem KPComparisonPair.exists_elliptic_replacement (hr : 0 < r)
    [t : TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
    [TotallyDisconnectedSpace E] (D : LocalSplitData (projection σ)) (ht : D.topology = t)
    [MeasurableSpace Fˣ] {ω : Fˣ →* ℂˣ} {P Q : Prop} (hpq : Q → ¬ P) :
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace E := borel _
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ {μZ : Measure Fˣ} {νZ : Measure (Subgroup.center E)}
      (d : KPComparisonPair hn K H c ε μZ νZ ω P Q),
    ∃ d' : KPComparisonPair hn K H c ε μZ νZ ω P Q,
      d'.HasEllipticSupport ∧
      (∀ (μ : Measure G) [μ.IsHaarMeasure] (W : Type) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ G W) (hπ : IsAdmissible π), π.IsIrreducible →
        Character.distribution μ π hπ d'.f = Character.distribution μ π hπ d.f) ∧
      ∀ (ν : Measure E) [ν.IsHaarMeasure] (W : Type) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ E W) (hπ : IsAdmissible π),
        (∀ a x, π (inl σ a) x = (ε.val a : ℂ) • x) →
        Character.distribution ν π hπ d'.ft = Character.distribution ν π hπ d.ft := by
  subst t
  let : TopologicalSpace E := D.topology
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro μZ νZ d
  by_cases hq : Q
  · refine ⟨d.ellipticCut hq D.continuous_projection (hpq hq), fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact kpTraceEllipticCut_support id continuous_id d.f (d.regular hq).1
    · exact kpTraceEllipticCut_support (projection σ) D.continuous_projection d.ft (d.regular hq).2
    · intro μ _
      exact kpTrace_linear_character_ellipticCut μ d.f (d.regular hq).1 (d.elliptic (.inr hq)).1
    · intro ν _
      exact kpTrace_cover_character_ellipticCut σ D hr hn ε ν d.ft (d.regular hq).2
        (d.elliptic (.inr hq)).2
  · refine ⟨d, fun h => (hq h).elim, ?_, ?_⟩ <;> intros <;> rfl

end Langlands.KazhdanPatterson
