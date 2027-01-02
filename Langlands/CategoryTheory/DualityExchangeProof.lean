import Langlands.CategoryTheory.DualityExchange

/-! # Mates of composites of contravariant functors -/

open CategoryTheory

namespace Langlands.CategoryTheory.DualityExchange

universe vC vM uC uM

theorem compositeMates : CompositeMatesStatement.{vC,vM,uC,uM} := by
  intro C M _ _ i j i' r s r' a b a' D E d e θ χ φ ψ hD hE
  have h : mateEquiv a' b.op (G := d.rightOp) (H := D.rightOp) θ.inv.rightOp =
      χ.hom.rightOp := by
    apply (mateEquiv a' b.op).eq_symm_apply.mp
    rw [← hD]
    ext X
    simp [mateEquiv]
  refine ⟨h, ?_⟩
  have hv := mateEquiv_vcomp a' b.op a (G₁ := d.rightOp) (H₁ := D.rightOp)
    θ.inv.rightOp φ.hom
  rw [h, hE] at hv
  convert hv using 1
  · congr 1
    ext X
    simp [TwoSquare.hComp]
    rfl
  · ext X
    simp [TwoSquare.vComp]
    rfl

end Langlands.CategoryTheory.DualityExchange
