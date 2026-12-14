import Langlands.Global.IntegralFiniteAdeles
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelesLocallyCompactProof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.RingTheory.Coprime.Basic

/-! # Selecting an invertible combination of two coprime finite adeles -/
noncomputable section
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter Set
open scoped Classical RestrictedProduct

namespace Langlands.Global

/-- The coprime locus is Borel by projecting the closed Bézout relation. -/
theorem measurableSet_isCoprime {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] [SigmaCompactSpace R]
    [MeasurableSpace (R × R)] [OpensMeasurableSpace (R × R)] :
    MeasurableSet {z : R × R | IsCoprime z.1 z.2} := by
  let S := {z : (R × R) × R × R | z.2.1 * z.1.1 + z.2.2 * z.1.2 = 1}
  have hs : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have ht := (isSigmaCompact_univ.of_isClosed_subset hs (subset_univ _)).image continuous_fst
  have he : Prod.fst '' S = {z : R × R | IsCoprime z.1 z.2} := by
    ext z
    constructor
    · rintro ⟨⟨z,a,b⟩,h,rfl⟩
      exact ⟨a,b,h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨(z,a,b),h,rfl⟩
  obtain ⟨C,hC,h⟩ := ht
  rw [← he, ← h]
  exact MeasurableSet.iUnion fun n => (hC n).isClosed.measurableSet

namespace FiniteAdeles

variable {F : Type*} [Field F] [NumberField F]
local notation "A" => FiniteAdeles F
local notation "V" => FinitePlace F

/-- An idempotent selecting coordinates of a finite adele. -/
def selector (S : Set V) : A :=
  ⟨fun v => if v ∈ S then 1 else 0, Eventually.of_forall fun v => by
    dsimp only
    split <;> simp⟩

theorem selector_apply (S : Set V) (v : V) : selector S v = if v ∈ S then 1 else 0 := rfl

theorem selector_mul (S : Set V) : selector S * selector S = selector S := by
  apply RestrictedProduct.ext
  intro v
  change selector S v * selector S v = selector S v
  rw [selector_apply]
  split <;> simp

/-- Invertibility follows from nonvanishing everywhere and integral inverses
at almost every place. -/
theorem isUnit_of_local (x : A) (hn : ∀ v, x v ≠ 0)
    (hi : ∀ᶠ v in cofinite, (x v)⁻¹ ∈ v.adicCompletionIntegers F) : IsUnit x := by
  let y : A := ⟨fun v => (x v)⁻¹, hi⟩
  have h : x * y = 1 := by
    apply RestrictedProduct.ext
    intro v
    exact mul_inv_cancel₀ (hn v)
  exact ⟨⟨x,y,h,(mul_comm _ _).trans h⟩,rfl⟩

/-- A pair without common local zeros, with a unit in the local integers at
almost every place, can be patched into one invertible finite adele. -/
theorem exists_selector_of_local (x y : A) (hn : ∀ v, x v ≠ 0 ∨ y v ≠ 0)
    (hi : ∀ᶠ v in cofinite, Valued.v (x v) = 1 ∨ Valued.v (y v) = 1) :
    ∃ S : Set V, IsUnit (selector S * x + (1 - selector S) * y) := by
  let S := {v : V | Valued.v (x v) = 1 ∨ (Valued.v (y v) ≠ 1 ∧ x v ≠ 0)}
  let z := selector S * x + (1 - selector S) * y
  have hx (v : V) (h : v ∈ S) : z v = x v := by
    change selector S v * x v + (1 - selector S v) * y v = x v
    simp [selector_apply,h]
  have hy (v : V) (h : v ∉ S) : z v = y v := by
    change selector S v * x v + (1 - selector S v) * y v = y v
    simp [selector_apply,h]
  refine ⟨S, isUnit_of_local z ?_ ?_⟩
  · intro v
    by_cases h : v ∈ S
    · rw [hx v h]
      rcases h with h | h
      · exact fun hz => by simp [hz] at h
      · exact h.2
    rw [hy v h]
    intro hz
    exact h (.inr ⟨by simp [hz],(hn v).resolve_right (not_not.mpr hz)⟩)
  · filter_upwards [hi] with v hv
    have he : Valued.v (z v) = 1 := by
      by_cases h : v ∈ S
      · rw [hx v h]
        exact h.elim id fun h => hv.resolve_right h.1
      rw [hy v h]
      exact hv.resolve_left fun he => h (.inl he)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀,he,inv_one]

theorem isCoprime_of_local (x y : A) (hn : ∀ v, x v ≠ 0 ∨ y v ≠ 0)
    (hi : ∀ᶠ v in cofinite, Valued.v (x v) = 1 ∨ Valued.v (y v) = 1) : IsCoprime x y := by
  obtain ⟨S,u,hu⟩ := exists_selector_of_local x y hn hi
  refine ⟨↑u⁻¹ * selector S, ↑u⁻¹ * (1-selector S), ?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,← hu,u.inv_mul]

theorem exists_selector_of_isCoprime {x y : A} (h : IsCoprime x y) :
    ∃ S : Set V, IsUnit (selector S * x + (1 - selector S) * y) := by
  obtain ⟨a,b,hab⟩ := h
  have he (v : V) : a v * x v + b v * y v = 1 :=
    congrArg (fun z : A => z v) hab
  apply exists_selector_of_local
  · intro v
    by_contra! h
    simpa [h.1,h.2] using he v
  · filter_upwards [a.cofinite_mem_adicCompletionIntegers,b.cofinite_mem_adicCompletionIntegers,
      x.cofinite_mem_adicCompletionIntegers,y.cofinite_mem_adicCompletionIntegers] with v ha hb hx hy
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at ha hb hx hy
    by_contra! h
    have hv := Valued.v.map_add (a v * x v) (b v * y v)
    rw [he, map_one, map_mul, map_mul] at hv
    refine (not_lt_of_ge hv) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) (hx.lt_of_ne h.1)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' hb) (hy.lt_of_ne h.2)

end FiniteAdeles
end Langlands.Global
