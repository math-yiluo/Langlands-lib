import Langlands.GroupScheme.Examples.SU5RelativeRoots
import Langlands.GroupScheme.Rational.ClosedRootSubsetStatements

/-! # Two disjoint closed subsets of the indivisible roots of SU₅ -/

noncomputable section

universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.SU5

open RelativeRoot

variable (k : Type u) [Field k]

abbrev axis (j : Fin 2) : cocharacterLattice (torus k) :=
  splitTorus.single _ (ULift.{u} (Fin 2)) ⟨j⟩

/-- A cocharacter separating the five lines by their weights. -/
def chamber : cocharacterLattice (torus k) := axis k 0 + axis k 0 + axis k 1

def evalAt (ν : cocharacterLattice (torus k)) : characterLattice (torus k) →ₗ[ℤ] ℤ :=
  (latticePairing (torus k)).flip ν

@[simp] theorem evalAt_axis (i j : Fin 2) :
    evalAt k (axis k i) (coord k j) = if i = j then 1 else 0 := by
  change latticePairing (torus k) (coord k j) (axis k i) = _
  rw [latticePairing_apply, axis, coord, splitTorus.single_comp_proj]
  by_cases h : i = j <;> simp [h]

@[simp] theorem evalAt_chamber (j : Fin 2) :
    evalAt k (chamber k) (coord k j) = if j = 0 then 2 else 1 := by
  change latticePairing (torus k) (coord k j) (axis k 0 + axis k 0 + axis k 1) = _
  rw [map_add, map_add]
  change evalAt k (axis k 0) (coord k j) + evalAt k (axis k 0) (coord k j) +
    evalAt k (axis k 1) (coord k j) = _
  fin_cases j <;> simp

private def value : Idx → ℤ :=
  Sum.elim (fun i => if i = 0 then 2 else 1)
    (Sum.elim (fun _ => 0) (fun i => -(if i = 0 then 2 else 1)))

private theorem value_injective : Function.Injective value := by
  have key : ∀ i j, value i = value j → i = j := by decide
  exact fun {i j} => key i j

private theorem evalAt_weight (i : Idx) : evalAt k (chamber k) (weight k i) = value i := by
  rcases i with i | i | i <;> simp [weight, value]

/-- The short root on the first plane. -/
abbrev short := coord k 0
/-- One root on both planes, with opposite signs. -/
abbrev minus := coord k 0 - coord k 1
/-- One root on both planes, with equal signs. -/
abbrev plus := coord k 1 - -coord k 0

/-- A singleton of short roots. -/
def S : Set (characterLattice (torus k)) := {short k}
/-- Two positive roots whose sum doubles the short root. -/
def X : Set (characterLattice (torus k)) := {minus k, plus k}

theorem sum_eq : minus k + plus k = short k + short k := by
  unfold minus plus short
  abel

theorem inter_eq_empty : S k ∩ X k = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro χ ⟨h, hx⟩
  obtain rfl : χ = short k := h
  rcases hx with h | h
  · have := congrArg (evalAt k (chamber k)) (show short k = minus k from h)
    norm_num [minus, short] at this
  · have := congrArg (evalAt k (chamber k)) (show short k = plus k from h)
    norm_num [plus, short] at this

variable (L : Type u) [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]

local instance : IsAffineHom (group k L).X.hom := (reductive k L).isAffineHom
local instance : Mono (inclusion k L).hom.hom.left := (maximal k L).isSplitSubtorus.mono

theorem generic : IsGenericCocharacter (inclusion k L) (chamber k) := by
  intro χ hχ
  obtain ⟨hn, x, y, rfl⟩ := (mem_relativeRoots k L χ).mp hχ
  change evalAt k (chamber k) (weight k x - weight k y) ≠ 0
  rw [map_sub, evalAt_weight, evalAt_weight, ne_eq, sub_eq_zero]
  exact fun h => hn (sub_eq_zero.mpr (congrArg _ (value_injective h)))

theorem primitive_of_eval_one {χ : characterLattice (torus k)}
    (he : evalAt k (axis k 0) χ = 1)
    (h : ∃ x y, weight k x - weight k y = χ) : χ ∈ indivisibleRoots (inclusion k L) := by
  refine ⟨(mem_relativeRoots k L χ).mpr ⟨?_, h⟩, ?_⟩
  · intro hz
    rw [hz, map_zero] at he
    contradiction
  · intro ψ _ m hm heq
    rw [← heq, map_nsmul, nsmul_eq_mul] at he
    have hd : (m : ℤ) ∣ 1 := ⟨_, he.symm⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
    omega

theorem short_mem : short k ∈ indivisibleRoots (inclusion k L) :=
  primitive_of_eval_one k L (by simp [short]) ⟨pos 0, middle, sub_zero _⟩

theorem minus_mem : minus k ∈ indivisibleRoots (inclusion k L) :=
  primitive_of_eval_one k L (by simp [minus]) ⟨pos 0, pos 1, rfl⟩

theorem plus_mem : plus k ∈ indivisibleRoots (inclusion k L) :=
  primitive_of_eval_one k L (by simp [plus]) ⟨pos 1, neg 0, rfl⟩

theorem double_mem : short k + short k ∈ relativeRoots (inclusion k L) := by
  refine (mem_relativeRoots k L _).mpr ⟨?_, pos 0, neg 0, sub_neg_eq_add _ _⟩
  intro h
  have := congrArg (evalAt k (axis k 0)) h
  norm_num [short] at this

private theorem double_not_mem {χ : characterLattice (torus k)}
    (h : χ ∈ indivisibleRoots (inclusion k L)) : χ + χ ∉ indivisibleRoots (inclusion k L) :=
  fun h₂ => h₂.2 χ h.1 2 (by decide) (two_smul _ χ)

theorem closed_S : IsClosedRootSubset (indivisibleRoots (inclusion k L)) (S k) := by
  refine ⟨Set.singleton_subset_iff.mpr (short_mem k L), ?_⟩
  simp only [S, Set.mem_singleton_iff, forall_eq]
  exact fun h => (double_not_mem k L (short_mem k L) h).elim

theorem closed_X : IsClosedRootSubset (indivisibleRoots (inclusion k L)) (X k) := by
  constructor
  · intro χ h
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact minus_mem k L
    · exact plus_mem k L
  · intro χ h ψ hψ hm
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at h hψ
    exfalso
    rcases h with rfl | rfl <;> rcases hψ with rfl | rfl
    · exact double_not_mem k L (minus_mem k L) hm
    · rw [sum_eq] at hm
      exact double_not_mem k L (short_mem k L) hm
    · rw [add_comm, sum_eq] at hm
      exact double_not_mem k L (short_mem k L) hm
    · exact double_not_mem k L (plus_mem k L) hm

theorem unipotent_X : IsUnipotentRootSubset (inclusion k L) (chamber k)
    (indivisibleRoots (inclusion k L)) (X k) := by
  refine ⟨closed_X k L, 1, ?_⟩
  intro χ h
  refine ⟨χ, ⟨(closed_X k L).1 h, ?_⟩, by rw [map_one]; rfl⟩
  change 0 < evalAt k (chamber k) χ
  simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl <;> norm_num [minus, plus]

theorem not_closed_S : ¬ IsClosedRootSubset (relativeRoots (inclusion k L)) (S k) := by
  intro h
  have he : short k + short k = short k := h.2 _ (Set.mem_singleton _) _ (Set.mem_singleton _) (double_mem k L)
  have := congrArg (evalAt k (axis k 0)) he
  norm_num [short] at this

theorem not_closed_X : ¬ IsClosedRootSubset (relativeRoots (inclusion k L)) (X k) := by
  intro h
  have hsum : minus k + plus k ∈ relativeRoots (inclusion k L) := by
    rw [sum_eq]
    exact double_mem k L
  have he := h.2 (minus k) (by simp [X]) (plus k) (by simp [X]) hsum
  simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with he | he <;> have := congrArg (evalAt k (axis k 0)) he <;>
    norm_num [minus, plus] at this

end Langlands.GroupScheme.SU5
