import Langlands.Algebra.SymmetricAlgebraEnvelopingSymmetrization
import Langlands.Algebra.SymmetricDerivation
import Langlands.Algebra.HarishChandra.LeviComponentFacts

/-! # Adjoint equivariance of enveloping symmetrization -/

noncomputable section

set_option autoImplicit false

open Function Langlands.Algebra.UniversalEnveloping
open scoped BigOperators

namespace Langlands.Algebra.HarishChandra

private def generatorProduct {M A : Type*} [Monoid A] {n : ℕ}
    (g : M → A) (a : Fin n → M) : A :=
  (List.ofFn (g ∘ a)).prod

private theorem generatorProduct_succ {M A : Type*} [Monoid A] {n : ℕ}
    (g : M → A) (a : Fin (n + 1) → M) :
    generatorProduct g a = g (a 0) * generatorProduct g (Fin.tail a) := by
  simp only [generatorProduct, List.ofFn_succ, List.prod_cons]
  rfl

private theorem leibniz_generatorProduct {M A : Type*} [Semiring A]
    (g : M → A) (f : M → M) (D : A → A)
    (h_one : D 1 = 0) (h_gen : ∀ a, D (g a) = g (f a))
    (h_mul : ∀ a b, D (a * b) = D a * b + a * D b)
    {n : ℕ} (a : Fin n → M) :
    D (generatorProduct g a) = ∑ i, generatorProduct g (update a i (f (a i))) := by
  induction n with
  | zero => simp [generatorProduct, h_one]
  | succ n ih =>
    simp only [generatorProduct_succ (n := n), h_mul, h_gen, ih, Fin.sum_univ_succ,
      update_self, Fin.tail_update_zero, Fin.tail_update_succ,
      update_of_ne (Fin.succ_ne_zero _).symm, Finset.mul_sum]
    rfl

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

local notation "S" => SymmetricAlgebra ℂ L
local notation "sym" => symmetricAlgebraSymmetrize ℂ L
local notation "der" => fun X : L => SymmetricDerivation.induced (LieAlgebra.ad ℂ L X)

private theorem commutatorMap_orderedWord (X : L) {n : ℕ} (a : Fin n → L) :
    commutatorMap X (orderedWord ℂ L n a) =
      ∑ i, orderedWord ℂ L n (update a i ⁅X, a i⁆) := by
  simpa only [orderedWord_apply, word, List.map_ofFn, generatorProduct] using
    leibniz_generatorProduct (UniversalEnvelopingAlgebra.ι ℂ) (fun x => ⁅X, x⁆)
      (commutatorMap X) (by simp [commutatorMap_apply]) (commutatorMap_ι X)
      (commutatorMap_mul X) a

private theorem commutatorMap_symmetricWord (X : L) {n : ℕ} (a : Fin n → L) :
    commutatorMap X (symmetricWord ℂ L n a) =
      ∑ i, symmetricWord ℂ L n (update a i ⁅X, a i⁆) := by
  simp only [symmetricWord_apply, map_smul, map_sum, ← Finset.smul_sum]
  congr 1
  simp only [commutatorMap_orderedWord]
  trans ∑ p : Equiv.Perm (Fin n), ∑ j : Fin n,
    orderedWord ℂ L n (update a j ⁅X, a j⁆ ∘ p)
  · apply Finset.sum_congr rfl
    intro p _
    apply Fintype.sum_equiv p
    intro i
    rw [update_comp_equiv, p.symm_apply_apply]
    rfl
  · exact Finset.sum_comm

private theorem algHom_tprod {n : ℕ} (a : Fin n → L) :
    SymmetricAlgebra.algHom ℂ L (TensorAlgebra.tprod ℂ L n a) =
      generatorProduct (SymmetricAlgebra.ι ℂ L) a := by
  simp only [TensorAlgebra.tprod_apply, map_list_prod, List.map_ofFn, generatorProduct]
  rfl

private theorem symmetrize_generatorProduct {n : ℕ} (a : Fin n → L) :
    sym (generatorProduct (SymmetricAlgebra.ι ℂ L) a) = symmetricWord ℂ L n a := by
  rw [← algHom_tprod, symmetricAlgebraSymmetrize_algHom, tensorSymmetrize_tprod]

private theorem induced_generatorProduct (X : L) {n : ℕ} (a : Fin n → L) :
    der X (generatorProduct (SymmetricAlgebra.ι ℂ L) a) =
      ∑ i, generatorProduct (SymmetricAlgebra.ι ℂ L) (update a i ⁅X, a i⁆) := by
  apply leibniz_generatorProduct _ (fun x => ⁅X, x⁆) _ (by simp)
  · intro x
    rw [SymmetricDerivation.induced_ι, LieAlgebra.ad_apply]
  · intro s t
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm t, add_comm]

/-- Normalized symmetrization intertwines the adjoint actions on the symmetric and
enveloping algebras. -/
theorem commutatorMap_symmetricAlgebraSymmetrize (X : L) (a : S) :
    commutatorMap X (sym a) = sym (der X a) := by
  let q := (SymmetricAlgebra.algHom ℂ L).toLinearMap
  have h : ((commutatorMap X).comp sym).comp q =
      ((sym).comp (der X).toLinearMap).comp q := by
    apply tensor_linearMap_ext ℂ L
    intro l
    change commutatorMap X (sym (q (tensorWord ℂ L l))) = sym (der X (q (tensorWord ℂ L l)))
    simp only [q, AlgHom.toLinearMap_apply, tensorWord_eq_tprod, algHom_tprod,
      symmetrize_generatorProduct, induced_generatorProduct, map_sum, commutatorMap_symmetricWord]
  obtain ⟨t, rfl⟩ := SymmetricAlgebra.algHom_surjective ℂ L a
  exact LinearMap.congr_fun h t

/-- The symmetrization of an adjoint-invariant symmetric element is central. -/
theorem symmetricAlgebraSymmetrize_mem_center_of_adInvariant {a : S} (ha : ∀ X : L, der X a = 0) :
    sym a ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) := by
  apply mem_center_of_commute_ι
  intro X
  apply sub_eq_zero.mp
  change commutatorMap X (sym a) = 0
  rw [commutatorMap_symmetricAlgebraSymmetrize, ha, map_zero]

/-- Normalized symmetrization of an adjoint invariant, as an element of the center. -/
def centralSymmetrization (a : S) (ha : ∀ X : L, der X a = 0) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) :=
  ⟨sym a, symmetricAlgebraSymmetrize_mem_center_of_adInvariant ha⟩

end Langlands.Algebra.HarishChandra
