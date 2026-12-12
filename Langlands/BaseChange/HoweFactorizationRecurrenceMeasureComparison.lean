import Langlands.BaseChange.HoweFactorizationRecurrenceCoordinates
import Langlands.BaseChange.TwistedOrbitalEquiv

/-! # Comparison of centralizer measures in two Howe descents -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open JacquetLanglands MeasureTheory TraceFormula

universe u v w z b

/-- If the upper pushforwards are equal and the embeddings agree on field
units, the lower centralizer measures are compatible with restriction. -/
def HoweFactorizationRecurrenceMeasureComparisonStatement : Prop :=
  ∀ (D : Type u) (M : Type v) (Q : Type w) (K : Type z) (G : Type b)
    [Field D] [Field M] [Field Q] [Field K] [Algebra M K] [MeasurableSpace G]
    (t m : ℕ),
    let L := GeneralLinear m M
    let H := GeneralLinear t D
    let H₀ := GeneralLinear m Q
    ∀ [TopologicalSpace L] [MeasurableSpace L] [BorelSpace L]
      [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
      [TopologicalSpace H₀] [MeasurableSpace H₀] [BorelSpace H₀]
      (φ : L ≃ₜ* H₀) (ρ : L →* H) (_hρ : Measurable ρ)
      (j : H → G) (_hj : MeasurableEmbedding j) (j₀ : H₀ → G)
      (B : Module.Basis (Fin m) M K) (y : Kˣ),
    let x := multiplicationMatrix B y
    let e := twistedCentralizerEquiv φ (.id _) (.id _) (fun _ => rfl) x
    IsRegularSemisimple x →
    (∀ a : Kˣ, j (ρ (multiplicationMatrix B a)) = j₀ (φ (multiplicationMatrix B a))) →
    ∀ (μ : Measure (glCentralizer (ρ x))) (μ₀ : Measure (glCentralizer (φ x))),
      μ.map (fun s : glCentralizer (ρ x) => j s.val) =
        μ₀.map (fun s : glCentralizer (φ x) => j₀ s.val) →
      μ.map Subtype.val =
        (μ₀.map e.symm).map (fun s : glCentralizer x => ρ s.val)

theorem howeFactorizationRecurrenceMeasureComparison :
    HoweFactorizationRecurrenceMeasureComparisonStatement.{u,v,w,z,b} := by
  intro D M Q K G _ _ _ _ _ _ t m L H H₀ _ _ _ _ _ _ _ _ _ φ ρ hρ j hj j₀ B y
    x e hreg hdiagram μ μ₀ hUpper
  have hEM : Measurable (e.symm : glCentralizer (φ x) → glCentralizer x) :=
    e.symm.continuous.measurable
  have hv : Measurable (Subtype.val : glCentralizer (ρ x) → H) := measurable_subtype_coe
  have hr : Measurable (fun s : glCentralizer x => ρ s.val) :=
    hρ.comp measurable_subtype_coe
  apply hj.map_injective
  rw [Measure.map_map hj.measurable hv, Measure.map_map hj.measurable hr,
    Measure.map_map (hj.measurable.comp hr) hEM]
  refine hUpper.trans (congrArg (fun f => μ₀.map f) ?_)
  funext s
  obtain ⟨a, ha⟩ := exists_multiplicationMatrix_of_mem_glCentralizer B y hreg
    (e.symm s).val (e.symm s).property
  have hs : φ (e.symm s).val = s.val := congrArg Subtype.val (e.apply_symm_apply s)
  change j₀ s.val = j (ρ (e.symm s).val)
  rw [← hs, ← ha, hdiagram]

#check HoweFactorizationRecurrenceMeasureComparisonStatement.{u,v,w,z,b}

end Langlands.BaseChange
