import Langlands.Global.LeftCosetHaarMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Langlands.Analysis.Local.LeftQuotientProduct

/-! # Measures on finite products of discrete left quotients -/

noncomputable section

open Function MeasureTheory Set Topology

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

universe u v

variable {ι : Type u} {H : ι → Type v} [∀ i, Group (H i)]
  (Γ : ∀ i, Subgroup (H i))

local notation "Γπ" => Subgroup.pi univ Γ

variable [∀ i, TopologicalSpace (H i)]

/-- A finite product of discrete subgroups is discrete in the product group. -/
theorem isDiscrete_pi [Fintype ι] (hΓ : ∀ i, IsDiscrete (Γ i : Set (H i))) :
    IsDiscrete (Γπ : Set (∀ i, H i)) := by
  let (i : ι) : DiscreteTopology (Γ i) := isDiscrete_iff_discreteTopology.mp (hΓ i)
  have h : IsInducing (Pi.map fun i => (Subtype.val : Γ i → H i)) :=
    IsInducing.piMap fun _ => IsInducing.subtypeVal
  have hrange : range (Pi.map fun i => (Subtype.val : Γ i → H i)) = (Γπ : Set (∀ i, H i)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩ i _
      exact (y i).property
    · intro hx
      exact ⟨(fun i => ⟨x i, hx i (mem_univ i)⟩), rfl⟩
  rw [← hrange]
  exact h.isDiscrete_range

section Measure

variable [Fintype ι] [∀ i, IsTopologicalGroup (H i)] [∀ i, PolishSpace (H i)]
  [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  (hΓ : ∀ i, IsDiscrete (Γ i : Set (H i)))

/-- The coordinatewise quotient equivalence with the existing measurable structures. -/
def piQuotientMeasurableEquiv : LeftCosetSpace Γπ ≃ᵐ (∀ i, LeftCosetSpace (Γ i)) := by
  let (i : ι) : T2Space (LeftCosetSpace (Γ i)) :=
    Langlands.QuotientIntegration.leftQuotient_t2Space (Γ i) ((Γ i).isClosed_of_isDiscrete (hΓ i))
  let (i : ι) : BorelSpace (LeftCosetSpace (Γ i)) := quotient_borelSpace (Γ i)
  let : T2Space (LeftCosetSpace Γπ) :=
    Langlands.QuotientIntegration.leftQuotient_t2Space Γπ
      (Subgroup.isClosed_of_isDiscrete Γπ (isDiscrete_pi Γ hΓ))
  let : BorelSpace (LeftCosetSpace Γπ) := quotient_borelSpace Γπ
  exact (Langlands.QuotientIntegration.leftQuotientPiHomeomorph Γ).toMeasurableEquiv

@[simp]
theorem piQuotientMeasurableEquiv_mk (x : ∀ i, H i) :
    piQuotientMeasurableEquiv Γ hΓ (mk Γπ x) = fun i => mk (Γ i) (x i) :=
  rfl

/-- The coordinatewise left quotient map carries the discrete quotient of a finite
product measure to the product of the individual discrete quotient measures. -/
def FiniteProductLeftCosetMeasureStatement : Prop :=
  ∀ {ι : Type u} [Fintype ι] {H : ι → Type v} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, PolishSpace (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, BorelSpace (H i)] (Γ : ∀ i, Subgroup (H i)) (hΓ : ∀ i, IsDiscrete (Γ i : Set (H i)))
    (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsMulLeftInvariant] [∀ i, IsLocallyFiniteMeasure (μ i)],
    MeasurePreserving (piQuotientMeasurableEquiv Γ hΓ)
      (discreteQuotientMeasure (Subgroup.pi univ Γ) (isDiscrete_pi Γ hΓ) (Measure.pi μ))
      (Measure.pi fun i => discreteQuotientMeasure (Γ i) (hΓ i) (μ i))

theorem finiteProductLeftCosetMeasure : FiniteProductLeftCosetMeasureStatement := by
  classical
  intro ι _ H _ _ _ _ _ _ Γ hΓ μ _ _
  let Δ := Subgroup.pi univ Γ
  let D (i : ι) := fundamentalDomain (Γ i) (hΓ i)
  have hD : IsFundamentalDomain Δ (univ.pi D) (Measure.pi μ) := by
    refine IsFundamentalDomain.mk' (MeasurableSet.univ_pi fun i =>
      measurableSet_fundamentalDomain (Γ i) (hΓ i)).nullMeasurableSet ?_
    intro x
    choose a ha hu using fun i => fundamentalDomain_unique (Γ i) (hΓ i) (x i)
    let γ : Δ := ⟨fun i => a i, fun i _ => (a i).property⟩
    refine ⟨γ, fun i _ => ha i, ?_⟩
    intro δ hδ
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (hu i ⟨δ.val i, δ.property i (mem_univ i)⟩ (hδ i (mem_univ i)))
  let e := piQuotientMeasurableEquiv Γ hΓ
  refine ⟨e.measurable, ?_⟩
  rw [discreteQuotientMeasure_eq Δ (isDiscrete_pi Γ hΓ) (Measure.pi μ) hD, quotientMeasure,
    Measure.map_map e.measurable (measurable_mk Δ), Measure.restrict_pi_pi]
  let (i : ι) : IsLocallyFiniteMeasure (discreteQuotientMeasure (Γ i) (hΓ i) (μ i)) :=
    isLocallyFiniteMeasure_discreteQuotientMeasure (Γ i) (hΓ i) (μ i)
  exact (measurePreserving_pi (fun i => (μ i).restrict (D i))
    (fun i => discreteQuotientMeasure (Γ i) (hΓ i) (μ i))
    (fun i => measurePreserving_mk (Γ i) (μ i) (D i))).map_eq

end Measure

end Langlands.Global.LeftCosetSpace
