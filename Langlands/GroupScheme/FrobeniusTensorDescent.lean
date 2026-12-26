import Langlands.GroupScheme.TensorGaloisPoint
import Mathlib.FieldTheory.Finite.Basic

/-! # Frobenius descent of tensor-valued points over a finite field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace Langlands.GroupScheme.FrobeniusTensorDescent

set_option backward.isDefEq.respectTransparency false

variable (k : Type u) [Field k] [Fintype k] (L : Type u) [Field L] [Algebra k L]

/-- An element of an extension field of a finite field `k` fixed by `x ↦ x ^ q` lies in `k`. -/
theorem mem_range_of_pow_card_eq {x : L} (hx : x ^ Fintype.card k = x) :
    x ∈ Set.range (algebraMap k L) := by
  classical
  by_contra hne
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have hP0 : (X ^ Fintype.card k - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hdeg : (X ^ Fintype.card k - X : L[X]).natDegree = Fintype.card k :=
    FiniteField.X_pow_card_sub_X_natDegree_eq L hq
  let Z : Finset L := insert x (Finset.univ.map ⟨algebraMap k L, (algebraMap k L).injective⟩)
  have hZ : Z.val ⊆ (X ^ Fintype.card k - X : L[X]).roots := by
    intro y hy
    rw [Polynomial.mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hy
      change (algebraMap k L a) ^ Fintype.card k = algebraMap k L a
      rw [← map_pow, FiniteField.pow_card]
  have hcard : Z.card = Fintype.card k + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_univ]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp h
    exact hne ⟨a, rfl⟩
  have := card_le_degree_of_subset_roots hZ
  omega

variable [Algebra.IsAlgebraic k L]

/-- The Frobenius automorphism `x ↦ x ^ q` of an algebraic extension of the finite field `k`. -/
abbrev frobenius : L ≃ₐ[k] L := FiniteField.frobeniusAlgEquivOfAlgebraic k L

/-- An element of the extension field fixed by the Frobenius lies in `k`. -/
theorem mem_range_of_frobenius_eq {x : L} (hx : frobenius k L x = x) :
    x ∈ Set.range (algebraMap k L) :=
  mem_range_of_pow_card_eq k L hx

variable (B : Type u) [CommRing B] [Algebra k B]

/-- A tensor fixed by the Frobenius on the field factor lies in the test algebra. -/
theorem mem_range_includeRight_iff (x : L ⊗[k] B) :
    x ∈ (Algebra.TensorProduct.includeRight : B →ₐ[k] L ⊗[k] B).range ↔
      TensorGaloisPoint.coefficientConjugate k L B (frobenius k L) x = x := by
  classical
  constructor
  · rintro ⟨a, rfl⟩
    simp [Algebra.TensorProduct.includeRight_apply]
  · intro hx
    let b := Module.Free.chooseBasis k B
    let v := (b.baseChange L).repr x
    have hv : ∀ i, v i ∈ Set.range (algebraMap k L) := by
      intro i
      apply mem_range_of_frobenius_eq k L
      change frobenius k L ((b.baseChange L).repr x i) = (b.baseChange L).repr x i
      rw [← TensorGaloisPoint.repr_coefficientConjugate, hx]
    choose c hc using hv
    refine ⟨∑ i ∈ v.support, c i • b i, ?_⟩
    change (Algebra.TensorProduct.includeRight : B →ₐ[k] L ⊗[k] B)
      (∑ i ∈ v.support, c i • b i) = x
    calc
      _ = ∑ i ∈ v.support, v i • (b.baseChange L) i := by
        simp only [map_sum, map_smul]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hc i, Module.Basis.baseChange_apply]
        simp [Algebra.TensorProduct.includeRight_apply, Algebra.smul_def]
      _ = x := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
          (b.baseChange L).linearCombination_repr x

variable (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]

/-- A tensor-valued point fixed by the Frobenius of the field factor descends to the test
algebra. -/
theorem exists_extend_eq (x : Lie.AffinePoints G (L ⊗[k] B))
    (hx : TensorGaloisPoint.conjugate k L B G (frobenius k L) x = x) :
    ∃ y : Lie.AffinePoints G B, TensorGaloisPoint.extend k L B G y = x := by
  apply CocharacterDatum.exists_affineMap_eq _
    (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)
  intro c
  apply (mem_range_includeRight_iff k L B _).mpr
  have h := congrArg (fun z => (CocharacterDatum.coord z).hom c) hx
  rw [TensorGaloisPoint.conjugate, CocharacterDatum.coord_affineMap] at h
  exact h

/-- The tensor-valued points coming from the test algebra are exactly the Frobenius-fixed
ones. -/
theorem mem_range_extend_iff (x : Lie.AffinePoints G (L ⊗[k] B)) :
    x ∈ Set.range (TensorGaloisPoint.extend k L B G) ↔
      TensorGaloisPoint.conjugate k L B G (frobenius k L) x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact TensorGaloisPoint.conjugate_extend k L B G _ y
  · intro hx
    exact exists_extend_eq k L B G x hx

/-- The descended point of a Frobenius-fixed tensor-valued point. -/
def descend (x : Lie.AffinePoints G (L ⊗[k] B))
    (hx : TensorGaloisPoint.conjugate k L B G (frobenius k L) x = x) : Lie.AffinePoints G B :=
  (exists_extend_eq k L B G x hx).choose

@[simp]
theorem extend_descend (x : Lie.AffinePoints G (L ⊗[k] B))
    (hx : TensorGaloisPoint.conjugate k L B G (frobenius k L) x = x) :
    TensorGaloisPoint.extend k L B G (descend k L B G x hx) = x :=
  (exists_extend_eq k L B G x hx).choose_spec

theorem descend_eq_iff (x : Lie.AffinePoints G (L ⊗[k] B))
    (hx : TensorGaloisPoint.conjugate k L B G (frobenius k L) x = x) (y : Lie.AffinePoints G B) :
    descend k L B G x hx = y ↔ TensorGaloisPoint.extend k L B G y = x := by
  constructor
  · rintro rfl
    exact extend_descend k L B G x hx
  · intro h
    apply TensorGaloisPoint.extend_injective k L B G
    rw [extend_descend, h]

end Langlands.GroupScheme.FrobeniusTensorDescent
