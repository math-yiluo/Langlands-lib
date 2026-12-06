import Langlands.Algebra.SymmetricAlgebraHomogeneous
import Langlands.Algebra.EnvelopingPBWSymbol
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # The linear symmetrization equivalence in finite dimension -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

open SymmetricGrading

variable {k : Type} {L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

private theorem polynomial_generator {r : ℕ} (b : Module.Basis (Fin r) k L) (x : L) :
    SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι k L x) =
      pbwLinearPolynomial b x := by
  have h : (SymmetricAlgebra.equivMvPolynomial b).toLinearMap.comp (SymmetricAlgebra.ι k L) =
      pbwLinearPolynomial b := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      SymmetricAlgebra.equivMvPolynomial_ι_apply, pbwLinearPolynomial_basis]
  exact LinearMap.congr_fun h x

variable [CharZero k]

private theorem pbwSymbol_symmetrize_prod {r : ℕ} (b : Module.Basis (Fin r) k L) (l : List L) :
    pbwSymbol b l.length (symmetricAlgebraSymmetrize k L ((l.map (SymmetricAlgebra.ι k L)).prod)) =
      SymmetricAlgebra.equivMvPolynomial b ((l.map (SymmetricAlgebra.ι k L)).prod) := by
  have hword : pbwSymbol b l.length (word k L l) =
      SymmetricAlgebra.equivMvPolynomial b ((l.map (SymmetricAlgebra.ι k L)).prod) := by
    rw [pbwSymbol_word, map_list_prod, List.map_map]
    simp only [Function.comp_def, polynomial_generator]
  rw [← hword]
  cases l with
  | nil => simp
  | cons x l =>
    have h := symmetricAlgebraSymmetrize_prod_sub_word_mem k L (x :: l)
    have hz := pbwSymbol_eq_zero_of_lt b (e := l.length)
      (d := (x :: l).length) (by simp) (by simpa only [List.length_cons, Nat.add_sub_cancel] using h)
    rwa [map_sub, sub_eq_zero] at hz

private theorem pbwSymbol_symmetrize {r : ℕ} (b : Module.Basis (Fin r) k L)
    {d : ℕ} {a : SymmetricAlgebra k L} (ha : a ∈ symmetricDegreeFiltration k L d) :
    pbwSymbol b d (symmetricAlgebraSymmetrize k L a) =
      SymmetricAlgebra.equivMvPolynomial b (component k L d a) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    rcases lt_or_eq_of_le hl with hlt | he
    · rw [component_prod, ite_eq_right hlt.ne, map_zero]
      apply pbwSymbol_eq_zero_of_lt b hlt
      exact symmetricAlgebraSymmetrize_prod_mem k L l
    · subst d
      rw [component_prod, ite_eq_left rfl]
      exact pbwSymbol_symmetrize_prod b l
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul c a _ ha => simp only [map_smul, ha]

private theorem symmetrize_eq_zero {r : ℕ} (b : Module.Basis (Fin r) k L)
    (d : ℕ) {a : SymmetricAlgebra k L} (ha : a ∈ symmetricDegreeFiltration k L d)
    (h : symmetricAlgebraSymmetrize k L a = 0) : a = 0 := by
  have h₀ (e : ℕ) (he : a ∈ symmetricDegreeFiltration k L e) : component k L e a = 0 := by
    apply (SymmetricAlgebra.equivMvPolynomial b).injective
    rw [← pbwSymbol_symmetrize b he, h, map_zero, map_zero]
  induction d with
  | zero =>
    have hs := sum_range_components_of_mem_symmetricDegreeFiltration k L ha
    change (∑ e ∈ Finset.range (0 + 1), component k L e a) = a at hs
    rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, h₀ 0 ha] at hs
    exact hs.symm
  | succ d ih =>
    have hd := h₀ (d + 1) ha
    apply ih
    rw [mem_symmetricDegreeFiltration_iff_components] at ha ⊢
    intro e he
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt he) with hEq | hLt
    · rw [← hEq]
      exact hd
    · exact ha e hLt

/-- Over a field of characteristic zero, the normalized symmetrization in finite dimension is
an isomorphism of vector spaces from the symmetric algebra to the enveloping algebra. -/
def symmetricAlgebraEnvelopingEquiv [FiniteDimensional k L] :
    SymmetricAlgebra k L ≃ₗ[k] UniversalEnvelopingAlgebra k L := by
  refine LinearEquiv.ofBijective (symmetricAlgebraSymmetrize k L) ⟨?_,
    symmetricAlgebraSymmetrize_surjective k L⟩
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro a ha
  rw [LinearMap.mem_ker] at ha
  obtain ⟨d, hd⟩ : ∃ d, a ∈ symmetricDegreeFiltration k L d := by
    refine ⟨(degreePolynomial k L a).natDegree, ?_⟩
    rw [mem_symmetricDegreeFiltration_iff_components]
    intro e he
    exact Polynomial.coeff_eq_zero_of_natDegree_lt he
  simpa only [Submodule.mem_bot] using symmetrize_eq_zero (Module.finBasis k L) d hd ha

@[simp] theorem symmetricAlgebraEnvelopingEquiv_apply [FiniteDimensional k L]
    (a : SymmetricAlgebra k L) :
    symmetricAlgebraEnvelopingEquiv a = symmetricAlgebraSymmetrize k L a := rfl

end Langlands.Algebra.UniversalEnveloping
