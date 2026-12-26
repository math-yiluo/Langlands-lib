import Langlands.Stabilization.Local.WeightedReal.OrbitalIndependence
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Order.Preorder.Finite
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion

/-! # Proof of independence of orbital functionals on distinct classes -/

noncomputable section

open Langlands.Endoscopy
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w x

section Conjugacy

variable {M : Type u} {X : Type v} [Group M] (B : TwistedSpace M X) (H : Subgroup M)

/-- Conjugacy by a subgroup is an equivalence relation. -/
theorem isConjugate_equivalence : Equivalence (B.IsConjugate H) where
  refl q := ⟨1, H.one_mem, Langlands.Endoscopy.SimultaneousTransfer.TwistedSpace.conj_one B q⟩
  symm := by
    rintro q q' ⟨y, hy, rfl⟩
    refine ⟨y⁻¹, H.inv_mem hy, ?_⟩
    rw [← B.conj_mul, mul_inv_cancel, Langlands.Endoscopy.SimultaneousTransfer.TwistedSpace.conj_one]
  trans := by
    rintro q q' q'' ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y * z, H.mul_mem hy hz, B.conj_mul y z q⟩

variable [TopologicalSpace M] [TopologicalSpace X]

theorem continuous_twistedSpace_conj (hB : B.IsTopological) (y : M) : Continuous (B.conj y) := by
  have hl : Continuous fun q : X => B.left y⁻¹ q :=
    hB.continuous_left.comp ((continuous_const : Continuous fun _ : X => y⁻¹).prodMk continuous_id)
  exact hB.continuous_right.comp (hl.prodMk (continuous_const : Continuous fun _ : X => y))

/-- The closure of a conjugacy class is stable under conjugation. -/
theorem conj_mem_closure_isConjugate (hB : B.IsTopological) {y : M} (hy : y ∈ H) (p₀ : X)
    {q : X} (hq : q ∈ closure {q' : X | B.IsConjugate H p₀ q'}) :
    B.conj y q ∈ closure {q' : X | B.IsConjugate H p₀ q'} := by
  have hsub : {q' : X | B.IsConjugate H p₀ q'} ⊆
      B.conj y ⁻¹' closure {q' : X | B.IsConjugate H p₀ q'} := by
    rintro _ ⟨z, hz, rfl⟩
    exact subset_closure ⟨z * y, H.mul_mem hz hy, B.conj_mul z y p₀⟩
  exact closure_minimal hsub (isClosed_closure.preimage (continuous_twistedSpace_conj B hB y)) hq

/-- A class meeting the closure of another class lies in that closure. -/
theorem isConjugate_subset_closure (hB : B.IsTopological) {p₀ p₁ : X}
    (h : p₀ ∈ closure {q : X | B.IsConjugate H p₁ q}) :
    {q : X | B.IsConjugate H p₀ q} ⊆ closure {q : X | B.IsConjugate H p₁ q} := by
  rintro _ ⟨y, hy, rfl⟩
  exact conj_mem_closure_isConjugate B H hB hy p₁ h

omit [TopologicalSpace M] in
/-- Two locally closed classes with the same closure coincide. -/
theorem isConjugate_of_closure_subset {p₀ p₁ : X}
    (hlc : IsLocallyClosed {q : X | B.IsConjugate H p₀ q})
    (h₁ : closure {q : X | B.IsConjugate H p₀ q} ⊆ closure {q : X | B.IsConjugate H p₁ q})
    (h₂ : closure {q : X | B.IsConjugate H p₁ q} ⊆ closure {q : X | B.IsConjugate H p₀ q}) :
    B.IsConjugate H p₀ p₁ := by
  obtain ⟨W, Z, hW, hZ, hWZ⟩ := hlc
  have hp₀ : p₀ ∈ {q : X | B.IsConjugate H p₀ q} := (isConjugate_equivalence B H).refl p₀
  obtain ⟨q, hqW, hq⟩ :=
    mem_closure_iff.1 (h₁ (subset_closure hp₀)) W hW (hWZ.subset hp₀).1
  have hqZ : q ∈ Z :=
    closure_minimal (hWZ.subset.trans Set.inter_subset_right) hZ (h₂ (subset_closure hq))
  have hq₀ : B.IsConjugate H p₀ q := hWZ.symm.subset ⟨hqW, hqZ⟩
  exact (isConjugate_equivalence B H).trans hq₀ ((isConjugate_equivalence B H).symm hq)

end Conjugacy

/-- Proof by induction on the finite set. A point whose class has maximal
closure among the classes in the set lies outside the closures of the other
classes. A test supported in the complement of those closures kills the other
terms and detects the term at that point, whose coefficient is therefore
zero unless its functional vanishes. -/
theorem orbitalIndependence {M : Type u} {X : Type v} [Group M]
    [TopologicalSpace M] [TopologicalSpace X] (B : TwistedSpace M X) (H : Subgroup M)
    {T : Type w} {V : Type x} [AddCommGroup V] [Module ℂ V]
    (ev : V → X → ℂ) (p : T → X) (O : T → V →ₗ[ℂ] ℂ) :
    OrbitalIndependenceStatement B H ev p O := by
  classical
  intro hB hlc hsupp hgerm s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro a hpair hsum
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let C : T → Set X := fun u => closure {q : X | B.IsConjugate H (p u) q}
  obtain ⟨t, ht, hmax⟩ := s.exists_maximalFor C hs
  have hout : ∀ u ∈ s.erase t, p t ∉ C u := by
    intro u hu hmem
    obtain ⟨hne, hus⟩ := Finset.mem_erase.1 hu
    have h₁ : C t ⊆ C u :=
      closure_minimal (isConjugate_subset_closure B H hB hmem) isClosed_closure
    have h₂ : C u ⊆ C t := hmax hus h₁
    exact hpair (Finset.mem_coe.2 ht) (Finset.mem_coe.2 hus) hne.symm
      (isConjugate_of_closure_subset B H (hlc t) h₁ h₂)
  have hU : IsOpen (⋃ u ∈ s.erase t, C u)ᶜ :=
    (isClosed_biUnion_finset fun u _ => isClosed_closure).isOpen_compl
  have hpU : p t ∈ (⋃ u ∈ s.erase t, C u)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact fun u hu => hout u hu
  have hta : a t • O t = 0 := by
    by_cases hO : O t = 0
    · rw [hO, smul_zero]
    obtain ⟨f, hfU, hf⟩ := hgerm t hO _ (hU.mem_nhds hpU)
    have hvan : ∀ u ∈ s.erase t, O u f = 0 := by
      intro u hu
      refine hsupp u f fun q hq => ?_
      by_contra hne
      exact hfU hne (Set.mem_iUnion₂.2 ⟨u, hu, subset_closure hq⟩)
    have hval := congrArg (fun L : V →ₗ[ℂ] ℂ => L f) hsum
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_eq_mul] at hval
    rw [← Finset.add_sum_erase s _ ht,
      Finset.sum_eq_zero (fun u hu => by rw [hvan u hu, mul_zero]), add_zero] at hval
    rw [(mul_eq_zero.1 hval).resolve_right hf, zero_smul]
  have hrest : ∑ u ∈ s.erase t, a u • O u = 0 := by
    rw [← Finset.add_sum_erase s _ ht, hta, zero_add] at hsum
    exact hsum
  have hih := ih (s.erase t) (Finset.erase_ssubset ht) a
    (hpair.mono (by simp only [Finset.coe_erase]; exact Set.sdiff_subset)) hrest
  intro u hu
  by_cases hut : u = t
  · rw [hut]; exact hta
  · exact hih u (Finset.mem_erase.2 ⟨hut, hu⟩)

end Langlands.Stabilization.Local.WeightedReal
