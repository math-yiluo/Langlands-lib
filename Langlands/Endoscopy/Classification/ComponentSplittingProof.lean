import Langlands.Endoscopy.Classification.ComponentSplitting
import Langlands.Representation.Smooth.Schur.Proof
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Simultaneous splitting by successive changes of inclusion -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Representation.IntertwiningMap
open scoped Classical

universe g v o r i

namespace ComponentSplitting
variable {G : Type g} [Group G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {J : Type o} [Fintype J] {U : J → Type r}
    [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]
    {τ : ∀ j, Representation ℂ G (U j)}

/-- A right inverse to one projection can replace its inclusion without
changing any other inclusion. The projections change by the inverse map. -/
theorem replace (S : Summands ρ τ) (j : J) (f : (τ j).IntertwiningMap ρ)
    (hf : ∀ y, S.proj j (f y) = y) :
    ∃ S' : Summands ρ τ, (∀ y, S'.inc j y = f y) ∧
      ∀ k, j ≠ k → ∀ y, S'.inc k y = S.inc k y := by
  let D := (f - S.inc j).comp (S.proj j)
  let F := Representation.IntertwiningMap.id ρ + D
  let H := Representation.IntertwiningMap.id ρ - D
  have hd (x : V) : D x = f (S.proj j x) - S.inc j (S.proj j x) := rfl
  have hsq (x : V) : D (D x) = 0 := by
    have h : S.proj j (D x) = 0 := by rw [hd, map_sub, hf, S.retract, sub_self]
    rw [hd, h, map_zero, map_zero, sub_self]
  have hHF (x : V) : H (F x) = x := by
    change x + D x - D (x + D x) = x
    rw [map_add, hsq, add_zero, add_sub_cancel_right]
  have hFH (x : V) : F (H x) = x := by
    change x - D x + D (x - D x) = x
    rw [map_sub, hsq, sub_zero, sub_add_cancel]
  let S' : Summands ρ τ := {
    inc := fun k => F.comp (S.inc k)
    proj := fun k => (S.proj k).comp H
    retract := by
      intro k y
      rw [comp_apply, comp_apply, hHF, S.retract]
    orthogonal := by
      intro k l h y
      rw [comp_apply, comp_apply, hHF, S.orthogonal k l h]
    total := by
      intro x
      simp only [comp_apply, ← map_sum, S.total, hFH] }
  refine ⟨S', ?_, ?_⟩
  · intro y
    change S.inc j y + D (S.inc j y) = f y
    rw [hd, S.retract, add_comm, sub_add_cancel]
  · intro k h y
    change S.inc k y + D (S.inc k y) = S.inc k y
    rw [hd, S.orthogonal j k h, map_zero, map_zero, sub_zero, add_zero]

variable {A : Type i} [AddCommGroup A] (T : A → ρ.IntertwiningMap ρ)

section Fourier
variable [Fintype A]

/-- The Fourier sum without its normalizing denominator. -/
def part (S : Summands ρ τ) (j : J) (χ : AddChar A ℂ) : (τ j).IntertwiningMap ρ :=
  ∑ a : A, χ (-a) • (T a).comp (S.inc j)

theorem part_eigen (ha : ∀ a b v, T (a + b) v = T a (T b v))
    (S : Summands ρ τ) (j : J) (χ : AddChar A ℂ) (a : A) (y : U j) :
    T a (part T S j χ y) = χ a • part T S j χ y := by
  simp only [part, Representation.IntertwiningMap.sum_apply,
    Representation.IntertwiningMap.smul_apply, comp_apply, map_sum, map_smul, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
  change χ (-b) • T a (T b (S.inc j y)) = χ a • χ (-(a+b)) • T (a+b) (S.inc j y)
  rw [ha, smul_smul, ← AddChar.map_add_eq_mul, show a + -(a+b) = -b by abel]

theorem part_total (h0 : ∀ v, T 0 v = v) (S : Summands ρ τ) (j : J) (y : U j) :
    ∑ χ : AddChar A ℂ, part T S j χ y = (Fintype.card A : ℂ) • S.inc j y := by
  simp only [part, Representation.IntertwiningMap.sum_apply,
    Representation.IntertwiningMap.smul_apply, comp_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, AddChar.sum_apply_eq_ite, neg_eq_zero]
  rw [Finset.sum_eq_single 0]
  · rw [ite_eq_left rfl, h0]
  · intro a _ ha
    rw [ite_eq_right ha, zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Some Fourier part projects nontrivially to the original summand.
Schur's lemma makes that projection scalar and allows rescaling. -/
theorem rightInverse [TopologicalSpace G] (h0 : ∀ v, T 0 v = v)
    (ha : ∀ a b v, T (a + b) v = T a (T b v)) (S : Summands ρ τ) (j : J)
    (hadm : IsAdmissible (τ j)) (hirr : (τ j).IsIrreducible) :
    ∃ (f : (τ j).IntertwiningMap ρ) (χ : AddChar A ℂ), (∀ y, S.proj j (f y) = y) ∧
      ∀ a y, T a (f y) = χ a • f y := by
  let := hirr
  let : Nontrivial (U j) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (τ j).asModule
  obtain ⟨z, hz⟩ := exists_ne (0 : U j)
  have hne : ∃ χ : AddChar A ℂ, S.proj j (part T S j χ z) ≠ 0 := by
    by_contra! h
    have e := congrArg (S.proj j) (part_total T h0 S j z)
    rw [map_sum, Finset.sum_eq_zero (fun χ _ => h χ), map_smul, S.retract] at e
    exact (smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card A : ℂ) ≠ 0)
      hz) e.symm
  obtain ⟨χ,hχ⟩ := hne
  obtain ⟨c,hc,-⟩ := admissibleSchur_scalarEndomorphism (τ j) hadm hirr
    ((S.proj j).comp (part T S j χ))
  have hm (y : U j) : S.proj j (part T S j χ y) = c • y := by
    exact congrArg (fun F : (τ j).IntertwiningMap (τ j) => F y) hc
  have hn : c ≠ 0 := fun h => hχ (by rw [hm,h,zero_smul])
  refine ⟨c⁻¹ • part T S j χ, χ, ?_, ?_⟩
  · intro y
    rw [Representation.IntertwiningMap.smul_apply, map_smul, hm, inv_smul_smul₀ hn]
  · intro a y
    rw [Representation.IntertwiningMap.smul_apply, map_smul, part_eigen T ha, smul_comm]

end Fourier

theorem partialSplitting [TopologicalSpace G] [Finite A]
    (h0 : ∀ v, T 0 v = v) (ha : ∀ a b v, T (a + b) v = T a (T b v))
    (S : Summands ρ τ) (hadm : ∀ j, IsAdmissible (τ j)) (hirr : ∀ j, (τ j).IsIrreducible)
    (s : Finset J) : ∃ S' : Summands ρ τ, ∀ j ∈ s, ∃ χ : AddChar A ℂ,
      ∀ a y, T a (S'.inc j y) = χ a • S'.inc j y := by
  let := Fintype.ofFinite A
  induction s using Finset.induction_on with
  | empty => exact ⟨S, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨f,χ,hf,hχ⟩ := rightInverse T h0 ha M j (hadm j) (hirr j)
    obtain ⟨N,hj',hk'⟩ := replace M j f hf
    refine ⟨N, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | h
    · exact ⟨χ, fun a y => by rw [hj', hχ]⟩
    · obtain ⟨μ,hμ⟩ := hM k h
      have hjk : j ≠ k := fun e => hj (e.symm ▸ h)
      exact ⟨μ, fun a y => by rw [hk' k hjk, hμ]⟩

end ComponentSplitting

theorem componentSplitting : ComponentSplittingStatement.{g,v,o,r,i} := by
  intro G _ _ V _ _ ρ J _ U _ _ τ S hadm hirr A _ _ T h0 ha
  obtain ⟨M,hM⟩ := ComponentSplitting.partialSplitting T h0 ha S hadm hirr Finset.univ
  choose χ hχ using fun j => hM j (Finset.mem_univ _)
  exact ⟨M, χ, hχ⟩

end Langlands.Endoscopy.Classification
