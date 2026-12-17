import Langlands.Endoscopy.Weighted.TameOperator
import Langlands.LocalField.AlgebraicExtensionValuationEmbeddings

/-! # Equivariance of the tame valuation, sections and reductions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v

/-- Multiplicative representatives transform with the same inertia
multiplier as the graded lines, even at negative depths. -/
def TameEquivarianceStatement : Prop :=
  ∀ {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B)
    (τ : TameOperator k) (σ : Gal(B.tameField/F)), τ.Realizes B σ →
    ∀ (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (z : AlgebraicClosure k),
      σ (P.sectionAt r hr z).val = (P.sectionAt r hr (τ.onGrade r z)).val

namespace TameGrading

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} (P : TameGrading B)

theorem val_invariant (σ : Gal(B.tameField/F)) (x : B.tameField) :
    P.graded.val (σ x) = P.graded.val x := by
  apply WithTop.map_injective (Rat.cast_injective (α := ℝ))
  rw [P.val_eq, P.val_eq]
  exact (LocalField.algebraicExtensionAddValuation_algHom F _ _ B.tameField.val (σ x)).trans
    ((LocalField.algebraicExtensionAddValuation_invariant F _ σ x).trans
      (LocalField.algebraicExtensionAddValuation_algHom F _ _ B.tameField.val x).symm)

/-- The induced additive map on a filtration piece. -/
def onPiece (σ : Gal(B.tameField/F)) (r : ℚ) : P.graded.piece r →+ P.graded.piece r where
  toFun x := ⟨σ x.val, by
    rw [P.graded.mem_piece, P.val_invariant]
    exact (P.graded.mem_piece _ _).mp x.property⟩
  map_zero' := Subtype.ext (map_zero σ)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)

theorem reduce_onPiece_zero (σ : Gal(B.tameField/F)) (r : ℚ) (x : P.graded.piece r) :
    P.graded.reduce r (P.onPiece σ r x) = 0 ↔ P.graded.reduce r x = 0 := by
  rw [P.graded.ker_reduce, P.graded.ker_reduce]
  change (r : WithTop ℚ) < P.graded.val (σ x.val) ↔ _
  rw [P.val_invariant]

theorem reduce_of_untame (r : ℚ) (hr : ringChar k ∣ r.den) (x : P.graded.piece r) :
    P.graded.reduce r x = 0 := by
  rw [P.graded.ker_reduce]
  refine lt_of_le_of_ne ((P.graded.mem_piece _ _).mp x.property) (fun h => ?_)
  exact P.graded.tame r x.val h.symm (by rwa [← Algebra.ringChar_eq k (AlgebraicClosure k)])

/-- The equality on representatives implies equivariance for every
element of every filtration piece. -/
theorem reduce_onPiece (h : TameEquivarianceStatement.{u,v}) (τ : TameOperator k)
    (σ : Gal(B.tameField/F)) (hσ : τ.Realizes B σ) (r : ℚ) (x : P.graded.piece r) :
    P.graded.reduce r (P.onPiece σ r x) = τ.onGrade r (P.graded.reduce r x) := by
  by_cases hr : ringChar k ∣ r.den
  · rw [P.reduce_of_untame r hr, P.reduce_of_untame r hr, map_zero]
  let y := P.sectionAt r hr (P.graded.reduce r x)
  have hy : P.onPiece σ r y = P.sectionAt r hr (τ.onGrade r (P.graded.reduce r x)) :=
    Subtype.ext (h P τ σ hσ r hr _)
  have hz : P.graded.reduce r (P.onPiece σ r (x - y)) = 0 := by
    rw [P.reduce_onPiece_zero, map_sub, reduce_sectionAt, sub_self]
  rwa [map_sub, map_sub, hy, reduce_sectionAt, sub_eq_zero] at hz

end TameGrading
end Langlands.Endoscopy.Weighted
