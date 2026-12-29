import Langlands.Representation.Compact.NormalizedAverageCoinvariants
import Langlands.Representation.Jacquet.DirectedCoinvariants

/-! # Detecting Jacquet relations by averaging over compact subgroups -/

namespace Langlands.Jacquet

open Langlands.Compact

universe uK uG uV uI

variable {k : Type uK} [Field k] {G : Type uG} [Group G] [TopologicalSpace G]
  {ι : Type uI}

/-- A directed cover by compact subgroups whose pro-orders are invertible in `k`. -/
def IsAveragingCover (k : Type uK) [Field k] (U : Subgroup G) (K : ι → Subgroup G) : Prop :=
  IsDirectedCover U K ∧ (∀ i, IsCompact (K i : Set G)) ∧ ∀ i, InvertibleProOrder k (K i)

variable [IsTopologicalGroup G] {V : Type uV} [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (hρ : IsSmooth ρ) {A B U : Subgroup G}

/-- Averaging over a compact subgroup of `U` preserves the class modulo `U`. -/
theorem mk_normalizedAverage_of_le (hle : A ≤ U) (hc : IsCompact (A : Set G))
    (ha : InvertibleProOrder k A) (v : V) :
    mk ρ U (normalizedAverage ρ hρ A hc ha v) = mk ρ U v :=
  map_normalizedAverage_const ρ hρ A hc ha (mk ρ U) v (mk ρ U v)
    fun g hg => mk_apply_subgroup ρ U ⟨g, hle hg⟩ v

/-- Vanishing persists upon enlarging the subgroup, with no normality assumption. -/
theorem normalizedAverage_eq_zero_of_le (hle : A ≤ B) (hcA : IsCompact (A : Set G))
    (haA : InvertibleProOrder k A) (hcB : IsCompact (B : Set G))
    (haB : InvertibleProOrder k B) {v : V} (hv : normalizedAverage ρ hρ A hcA haA v = 0) :
    normalizedAverage ρ hρ B hcB haB v = 0 :=
  (normalizedAverage_eq_zero_iff ρ hρ B hcB haB v).mpr (mk_eq_zero_mono ρ hle
    ((normalizedAverage_eq_zero_iff ρ hρ A hcA haA v).mp hv))

variable (K : ι → Subgroup G) (h : IsAveragingCover k U K)

/-- A vector has zero class exactly when one member's average kills it. -/
theorem mk_eq_zero_iff_exists_normalizedAverage (v : V) :
    mk ρ U v = 0 ↔ ∃ i, normalizedAverage ρ hρ (K i) (h.2.1 i) (h.2.2 i) v = 0 := by
  rw [mk_eq_zero_iff_of_directed ρ K h.1]
  exact exists_congr fun i => (normalizedAverage_eq_zero_iff ρ hρ (K i) (h.2.1 i) (h.2.2 i) v).symm

/-- A finite set of vectors with zero classes has one common killing average. -/
theorem forall_mk_eq_zero_iff_exists_normalizedAverage {s : Set V} (hs : s.Finite) :
    (∀ v ∈ s, mk ρ U v = 0) ↔
      ∃ i, ∀ v ∈ s, normalizedAverage ρ hρ (K i) (h.2.1 i) (h.2.2 i) v = 0 := by
  rw [forall_mk_eq_zero_iff_of_directed ρ K h.1 hs]
  exact exists_congr fun i => forall_congr' fun v => forall_congr' fun _ =>
    (normalizedAverage_eq_zero_iff ρ hρ (K i) (h.2.1 i) (h.2.2 i) v).symm

/-- One member works as a bound beyond which every average kills the entire finite set. -/
theorem forall_mk_eq_zero_iff_eventually_normalizedAverage {s : Set V} (hs : s.Finite) :
    (∀ v ∈ s, mk ρ U v = 0) ↔ ∃ i, ∀ j, K i ≤ K j →
      ∀ v ∈ s, normalizedAverage ρ hρ (K j) (h.2.1 j) (h.2.2 j) v = 0 := by
  rw [forall_mk_eq_zero_iff_exists_normalizedAverage ρ hρ K h hs]
  exact exists_congr fun i => ⟨fun hi j hij v hv => normalizedAverage_eq_zero_of_le ρ hρ
    hij (h.2.1 i) (h.2.2 i) (h.2.1 j) (h.2.2 j) (hi v hv), fun hi => hi i le_rfl⟩

end Langlands.Jacquet
