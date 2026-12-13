import Langlands.Representation.RealReductive.BlattnerPartitionCancellation
import Langlands.Algebra.HarishChandra.CartanModuleWeights
import Batteries.Tactic.OpenPrivate

/-! # Weight multiplicities of bases indexed by root exponents -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Algebra.HarishChandra Module
open private weightBasis_coord_eq_zero from Langlands.Algebra.HarishChandra.CartanModuleWeights

attribute [local instance 100] LieRing.ofAssociativeRing

section Exponents

variable {I M : Type*} [Fintype I] [AddCommGroup M] {P : Set M}
  (S : Set I) (r : I → M) (hr : Set.BijOn r S P)

/-- Exponents supported on the permitted indices. -/
abbrev Exponents := {e : I → ℕ // ∀ i, e i ≠ 0 → i ∈ S}

/-- The multiset containing the root at each index with its indicated multiplicity. -/
def parts (e : Exponents S) := ∑ i, Multiset.replicate (e.val i) (r i)

theorem sum_parts (e : Exponents S) : (parts S r e).sum = ∑ i, e.val i • r i := by
  change Multiset.sumAddMonoidHom (parts S r e) = _
  rw [parts, map_sum]
  simp

omit [AddCommGroup M] in
include hr in
theorem count_parts [DecidableEq M] (e : Exponents S) {i : I} (hi : i ∈ S) :
    (parts S r e).count (r i) = e.val i := by
  rw [parts, Multiset.count_sum', Finset.sum_eq_single i]
  · exact Multiset.count_replicate_self _ _
  · intro j _ hji
    rw [Multiset.count_replicate]
    split_ifs with h
    · by_contra he
      exact hji (hr.injOn (e.property j he) hi h)
    · rfl
  · simp

omit [AddCommGroup M] in
include hr in
theorem mem_parts (e : Exponents S) {a : M} (ha : a ∈ parts S r e) : a ∈ P := by
  classical
  by_contra h
  apply (Multiset.count_pos.mpr ha).ne'
  rw [parts, Multiset.count_sum']
  apply Finset.sum_eq_zero
  intro i _
  rw [Multiset.count_replicate]
  split_ifs with he
  · by_contra hi
    exact h (he ▸ hr.mapsTo (e.property i hi))
  · rfl

/-- The exponents of total weight `x` correspond to multiset partitions of `x`
when the permitted indices label the roots bijectively. -/
def exponentPartitionEquiv (hr : Set.BijOn r S P) (x : M) :
    {e : Exponents S // (∑ i, e.val i • r i) = x} ≃ Partitions P x := by
  classical
  let f (e : {e : Exponents S // (∑ i, e.val i • r i) = x}) : Partitions P x :=
    ⟨parts S r e.val, fun _ => mem_parts S r hr e.val, (sum_parts S r e.val).trans e.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro e d h
    have he : parts S r e.val = parts S r d.val := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · rw [← count_parts S r hr e.val hi, ← count_parts S r hr d.val hi, he]
    · exact (not_ne_iff.mp (mt (e.val.property i) hi)).trans
        (not_ne_iff.mp (mt (d.val.property i) hi)).symm
  · intro m
    let e : Exponents S := ⟨fun i => if i ∈ S then m.val.count (r i) else 0,
      fun i hi => by by_contra h; simp [h] at hi⟩
    have he : parts S r e = m.val := by
      apply Multiset.ext'
      intro a
      by_cases ha : a ∈ P
      · obtain ⟨i, hi, rfl⟩ := hr.surjOn ha
        rw [count_parts S r hr e hi]
        simp [e, hi]
      · rw [Multiset.count_eq_zero_of_notMem (mt (mem_parts S r hr e) ha),
          Multiset.count_eq_zero_of_notMem (mt (m.property.1 a) ha)]
    exact ⟨⟨e, by rw [← sum_parts, he, m.property.2]⟩, Subtype.ext he⟩

end Exponents

variable {L V J : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  {H : LieSubalgebra ℂ L} (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- In a weight basis of arbitrary cardinality, a finite fibre counts the
dimension of its simultaneous weight space. -/
theorem finite_weight_fibre (b : Basis J ℂ V) (η : J → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (X : H), d (X : L) (b i) = η i X • b i) (χ : H →ₗ[ℂ] ℂ)
    [Finite {i // η i = χ}] :
    FiniteDimensional ℂ (lieHomWeightSpace d χ) ∧
      finrank ℂ (lieHomWeightSpace d χ) = Nat.card {i // η i = χ} := by
  classical
  have he : lieHomWeightSpace d χ =
      Submodule.span ℂ (Set.range fun i : {i // η i = χ} => b i) := by
    apply le_antisymm
    · intro v hv
      rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : η i = χ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [← Basis.coord_apply, weightBasis_coord_eq_zero b η hb hv hi, zero_smul]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact mem_lieHomWeightSpace.mpr fun X => by simpa only [i.property] using hb i X
  let := Fintype.ofFinite {i // η i = χ}
  let c := Basis.span
    (b.linearIndependent.comp (f := fun i : {i // η i = χ} => (i : J)) Subtype.val_injective)
  rw [he, Nat.card_eq_fintype_card]
  exact ⟨Module.Finite.of_basis c, finrank_eq_card_basis c⟩

/-- A weight basis indexed by root exponents gives the partition formula at
every weight, shifted by the weight of the constant monomial. -/
theorem exponent_weight_formula {I : Type*} [Fintype I] (S : Set I)
    (r : I → H →ₗ[ℂ] ℂ) {P : Set (H →ₗ[ℂ] ℂ)} (hr : Set.BijOn r S P)
    (hP : P.Finite) (p : (H →ₗ[ℂ] ℂ) →+ ℝ) (hp : ∀ a ∈ P, 0 < p a)
    (ν : H →ₗ[ℂ] ℂ) (b : Basis (Exponents S) ℂ V)
    (hb : ∀ e (X : H), d (X : L) (b e) = (ν + ∑ i, e.val i • r i) X • b e)
    (χ : H →ₗ[ℂ] ℂ) :
    FiniteDimensional ℂ (lieHomWeightSpace d χ) ∧
      finrank ℂ (lieHomWeightSpace d χ) = Nat.card (Partitions P (χ - ν)) := by
  let η (e : Exponents S) := ν + ∑ i, e.val i • r i
  let f : {e // η e = χ} ≃ Partitions P (χ - ν) :=
    (Equiv.subtypeEquivRight (fun e => by
      change ν + (∑ i, e.val i • r i) = χ ↔ (∑ i, e.val i • r i) = χ - ν
      rw [eq_sub_iff_add_eq, add_comm ν])).trans (exponentPartitionEquiv S r hr (χ - ν))
  have := finite_partitions p hp hP (χ - ν)
  have := Finite.of_injective f f.injective
  rw [← Nat.card_congr f]
  exact finite_weight_fibre d b η hb χ

end Langlands.RealReductive.Zuckerman
