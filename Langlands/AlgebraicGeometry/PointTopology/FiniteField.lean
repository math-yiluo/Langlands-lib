import Langlands.AlgebraicGeometry.PointTopology.ProductRingPoints
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.KrullTopology
import WeilConjectures.Mathlib.FieldTheory.Finite.Basic

/-! # Geometric points of schemes over finite fields -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.PointTopology

universe u

/-- The coefficient action of a field automorphism on points over a field. -/
noncomputable def RingPoint.coefficientEquiv {k L : Type u} [Field k] [Field L] [Algebra k L]
    (X : Over (Spec (CommRingCat.of k))) (γ : L ≃ₐ[k] L) :
    RingPoint k X L ≃ RingPoint k X L where
  toFun := RingPoint.changeRing γ.toAlgHom
  invFun := RingPoint.changeRing γ.symm.toAlgHom
  left_inv x := by
    unfold RingPoint.changeRing
    unfold RingPoint at x
    rw [← Category.assoc, ← ringTestMap_comp, show γ.symm.toAlgHom.comp γ.toAlgHom = AlgHom.id k L
      from by ext a; exact γ.symm_apply_apply a, ringTestMap_id, Category.id_comp]
  right_inv x := by
    unfold RingPoint.changeRing
    unfold RingPoint at x
    rw [← Category.assoc, ← ringTestMap_comp, show γ.toAlgHom.comp γ.symm.toAlgHom = AlgHom.id k L
      from by ext a; exact γ.apply_symm_apply a, ringTestMap_id, Category.id_comp]

/-- Rational points are precisely the fixed geometric points. For local finite
type all geometric points have open stabilizers and are periodic. For finite
type every positive power has finitely many fixed points. -/
def FiniteFieldPointStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Over (Spec (CommRingCat.of k))),
    let τ := RingPoint.coefficientEquiv X (FiniteField.geometricFrobenius k (AlgebraicClosure k))
    (∀ x : RingPoint k X (AlgebraicClosure k), τ x = x ↔
      ∃! y : RingPoint k X k, RingPoint.changeRing (Algebra.ofId k (AlgebraicClosure k)) y = x) ∧
    ∀ [LocallyOfFiniteType X.hom],
      (∀ x : RingPoint k X (AlgebraicClosure k),
        IsOpen {γ : Gal(AlgebraicClosure k/k) | RingPoint.coefficientEquiv X γ x = x} ∧
        ∃ n : ℕ, 0 < n ∧ (τ : _ → _)^[n] x = x) ∧
      ∀ [QuasiCompact X.hom], Finite (RingPoint k X k) ∧
        ∀ n : ℕ, Finite {x : RingPoint k X (AlgebraicClosure k) // (τ : _ → _)^[n+1] x = x}

end Langlands.AlgebraicGeometry.PointTopology
