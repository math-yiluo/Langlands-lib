import Langlands.Covering.KazhdanPatterson.KPTraceCoverTensor
import Langlands.Covering.KazhdanPatterson.KPTraceLinearTensor

/-! # Normalization forced by a uniform tensor formula -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory
open scoped RestrictedProduct Classical

section
variable {Y P M : Type*} [Group Y] [TopologicalSpace Y] [Group P] [TopologicalSpace P]
  [MeasurableSpace P] [Group M] [TopologicalSpace M] [MeasurableSpace (Subgroup.center M)]
  (e : Y ≃ₜ* P × M) (α : Measure P) (ν : Measure (Subgroup.center M)) (ω : Subgroup.center M →* ℂˣ)

/-- The global functional obtained by evaluating a split central average at the identity. -/
def kpTraceSplitFunctional (k : Y → ℂ) : ℂ := centerAverage ν ω (kpTraceSplitAverage e α k) 1

@[simp] theorem kpTraceSplitFunctional_zero : kpTraceSplitFunctional e α ν ω 0 = 0 := by
  simp [kpTraceSplitFunctional, centerAverage, kpTraceSplitAverage]

end

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {H : Type*} {c : ℂ}

/-- A uniform product formula on tests obtained by zeroing finitely many factors
forces the transformed factors to be one almost everywhere. -/
theorem kpTraceTensorSupport (r : H → Πʳ i, [G i, K i])
    (T : (H → ℂ) → ℂ) (hT : T 0 = 0) (a : ∀ i, (G i → ℂ) → ℂ)
    (hc : c ≠ 0) (f : ∀ i, G i → ℂ) (hf : ∀ᶠ i in cofinite, ∀ k ∈ K i, f i k = 1)
    (h : ∀ g : ∀ i, G i → ℂ, (∀ i, g i = 0 ∨ g i = f i) → (∀ᶠ i in cofinite, g i = f i) →
      T (fun y => ∏ᶠ i, g i (r y i)) = (∏ᶠ i, a i (g i)) * c) :
    ∀ᶠ i in cofinite, a i (f i) = 1 := by
  cases isEmpty_or_nonempty ι with
  | inl he => exact Eventually.of_forall fun i => isEmptyElim i
  | inr hn =>
    obtain ⟨j⟩ := hn
    let g : ∀ i, G i → ℂ := fun i => if i = j then 0 else f i
    have he : ∀ᶠ i in cofinite, g i = f i :=
      (eventually_cofinite_ne j).mono fun _ hi => ite_eq_right hi
    have hz : (fun y => ∏ᶠ i, g i (r y i)) = (0 : H → ℂ) := by
      funext y
      apply finprod_eq_zero _ j (by simp [g])
      apply eventually_cofinite.mp
      filter_upwards [he,hf,(r y).eventually] with i hi hu hk
      rw [hi, hu _ hk]
    have hp := h g (fun i => by by_cases hi : i = j <;> simp [g,hi]) he
    rw [hz,hT] at hp
    have hne : (∏ᶠ i, a i (g i)) ≠ 1 := fun e => hc (by simpa [e] using hp.symm)
    have hu : ∀ᶠ i in cofinite, a i (g i) = 1 :=
      eventually_cofinite.mpr (hasFiniteMulSupport_of_finprod_ne_one hne)
    filter_upwards [he,hu] with i hi hui
    rwa [← hi]

namespace kpTraceCentreCoordinates

variable [∀ i, TopologicalSpace (G i)] [Group H] [TopologicalSpace H]

theorem linearTensor_support (q : (Πʳ i, [G i, K i]) ≃ₜ* H)
    (T : (H → ℂ) → ℂ) (hT : T 0 = 0) (a : ∀ i, (G i → ℂ) → ℂ) (hc : c ≠ 0)
    (h : ∀ g : ∀ i, G i → ℂ, (∀ i, Continuous (g i)) → (∀ i, HasCompactSupport (g i)) →
      (∀ᶠ i in cofinite, ∀ x, g i x = if x ∈ K i then 1 else 0) →
      T (linearTensor q g) = (∏ᶠ i, a i (g i)) * c)
    (f : ∀ i, G i → ℂ) (hf : ∀ i, Continuous (f i)) (hfK : ∀ i, HasCompactSupport (f i))
    (ht : ∀ᶠ i in cofinite, ∀ x, f i x = if x ∈ K i then 1 else 0) :
    ∀ᶠ i in cofinite, a i (f i) = 1 := by
  refine kpTraceTensorSupport q.symm T hT a hc f
    (ht.mono fun i hi k hk => (hi k).trans (ite_eq_left hk)) ?_
  intro g hg he
  apply h g
  · intro i
    rcases hg i with hi|hi <;> rw [hi]
    · exact continuous_const
    · exact hf i
  · intro i
    rcases hg i with hi|hi <;> rw [hi]
    · exact HasCompactSupport.zero
    · exact hfK i
  · filter_upwards [he,ht] with i hi hu
    rwa [hi]

end kpTraceCentreCoordinates

namespace RestrictedProductCocycleData

attribute [local instance] trivialCoefficientAction
variable [Nonempty ι] {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData K A)
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
local notation "L" => fun i => NormalizedTwoCocycle.Extension (D.localCocycle i)

theorem restrictedTensor_support (χ : A →* ℂˣ) (T : (D.cocycle.Extension → ℂ) → ℂ)
    (hT : T 0 = 0) (a : ∀ i, (L i → ℂ) → ℂ) (hc : c ≠ 0)
    (h : ∀ g : ∀ i, L i → ℂ, D.IsGenuineLocalFactors χ g → (∀ i, Continuous (g i)) →
      (∀ i, HasCompactSupport (g i)) → (∀ᶠ i in cofinite, ∀ x, g i x ≠ 0 → x.right ∈ K i) →
      T (D.restrictedTensor g) = (∏ᶠ i, a i (g i)) * c)
    (f : ∀ i, L i → ℂ) (hχ : D.IsGenuineLocalFactors χ f)
    (hf : ∀ i, Continuous (f i)) (hfK : ∀ i, HasCompactSupport (f i))
    (ht : ∀ᶠ i in cofinite, ∀ x, f i x ≠ 0 → x.right ∈ K i) :
    ∀ᶠ i in cofinite, a i (f i) = 1 := by
  refine kpTraceTensorSupport (K := D.liftedLevel) (fun y => (D.coverMap_surjective y).choose)
    T hT a hc f hχ.eventually_eq_one ?_
  intro g hg he
  apply h g
  · constructor
    · intro i b x
      rcases hg i with hi|hi <;> rw [hi]
      · simp
      · exact hχ.genuine i b x
    · filter_upwards [he,hχ.eventually_eq_one] with i hi hu
      rwa [hi]
  · intro i
    rcases hg i with hi|hi <;> rw [hi]
    · exact continuous_const
    · exact hf i
  · intro i
    rcases hg i with hi|hi <;> rw [hi]
    · exact HasCompactSupport.zero
    · exact hfK i
  · filter_upwards [he,ht] with i hi hu
    rwa [hi]

end RestrictedProductCocycleData
end Langlands.KazhdanPatterson
