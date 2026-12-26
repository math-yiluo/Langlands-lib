import Langlands.Endoscopy.EllipticSL2.Regularity
import Mathlib.Data.Fintype.Parity

/-! # Central translation on matching pairs for elliptic SL₂ -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

section Algebra

variable {F : Type} [Field F] {d : F}

/-- The central element of the norm-one torus mapping to `-I`. -/
def torusMinusOne (d : F) : Torus d :=
  ⟨-1, by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change Algebra.norm F (-1 : Extension d) = 1
    rw [norm_eq, QuadraticAlgebra.norm_def]
    simp⟩

@[simp] theorem torusMinusOne_mul_val (z : Torus d) :
    (torusMinusOne d * z).val.val = -z.val.val := by
  change (-1 : Extension d) * z.val.val = _
  exact neg_one_mul _

@[simp] theorem torusMinusOne_sq (d : F) : torusMinusOne d ^ 2 = 1 := by
  apply Subtype.ext
  apply Units.ext
  rw [sq, torusMinusOne_mul_val]
  exact neg_neg (1 : Extension d)

@[simp] theorem embed_torusMinusOne_mul (z : Torus d) :
    embed d (torusMinusOne d * z) = -embed d z := by
  apply Subtype.ext
  rw [embed_val, torusMinusOne_mul_val, map_neg, Matrix.SpecialLinearGroup.coe_neg, embed_val]

@[simp] theorem scaled_torusMinusOne_mul (z : Torus d) (u : Fˣ) :
    scaled (torusMinusOne d * z) u = -scaled z u := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_neg]
  simp only [scaled, torusMinusOne_mul_val, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem orbitRep_torusMinusOne_mul (z : Torus d) (u : Fˣ) (i : Bool) :
    orbitRep (torusMinusOne d * z) u i = -orbitRep z u i := by
  cases i <;> simp only [orbitRep, embed_torusMinusOne_mul, scaled_torusMinusOne_mul]

@[simp] theorem matches_central_iff (z : Torus d) (δ : SL(2, F)) :
    Matches (torusMinusOne d * z) (-δ) ↔ Matches z δ := by
  simp only [Matches, torusMinusOne_mul_val, QuadraticAlgebra.im_neg, neg_ne_zero,
    embed_torusMinusOne_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, neg_inj]

/-- Central eigenvalue for left translation by `-I` on the group. -/
def HasCentralSign (ε : ℂ) (f : SL(2, F) → ℂ) : Prop := ∀ δ, f (-δ) = ε * f δ

variable [Fact (¬ IsSquare d)]

/-- The central condition on transfer from the `ε` eigenspace on the group. -/
def HasTransferSign (ε : ℂ) (g : Torus d → ℂ) : Prop :=
  ∀ z, g (torusMinusOne d * z) = normWeight d (-1) * ε * g z

@[simp] theorem classSign_central (z : Torus d) (δ : SL(2, F)) :
    classSign (torusMinusOne d * z) (-δ) = classSign z δ := by
  simp only [classSign_eq, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
    torusMinusOne_mul_val, QuadraticAlgebra.im_neg, neg_div_neg_eq]

theorem factor_central (v : AbsoluteValue F ℝ) (L : ℂ) (hl : LocalClasses d)
    (z : Torus d) (δ : SL(2, F)) :
    factor v L (torusMinusOne d * z) (-δ) = normWeight d (-1) * factor v L z δ := by
  by_cases h : Matches z δ
  · rw [factor_eq_entry v L hl ((matches_central_iff z δ).mpr h), factor_eq_entry v L hl h]
    have hw : normWeight d (-(δ.val 0 1)) = normWeight d (-1) * normWeight d (δ.val 0 1) := by
      simpa only [neg_one_mul] using normWeight_mul hl (-1) (δ.val 0 1)
    simp only [rootFactor, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, hw,
      Matrix.trace_neg, neg_sq]
    ring
  · simp [factor, h]

end Algebra

section Orbital

theorem dilate_neg {F : Type} [NormedField F] (u : Fˣ) (δ : SL(2, F)) :
    dilate u (-δ) = -(dilate u δ) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_neg, dilate_val, dilate_val, Matrix.SpecialLinearGroup.coe_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

variable {F : Type} [NontriviallyNormedField F] [MeasurableSpace (SL(2, F))]
  (μ : Measure (SL(2, F)))

theorem groupOrbit_neg (f : SL(2, F) → ℂ) (δ : SL(2, F)) :
    groupOrbit μ f (-δ) = groupOrbit μ (fun x => f (-x)) δ := by
  simp only [groupOrbit, mul_neg, neg_mul]

variable {d : F} [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)] (dt : Measure (Torus d))

theorem regularTransfer_central (f : SL(2, F) → ℂ) (v : AbsoluteValue F ℝ) (L : ℂ)
    (t u : Fˣ) (hl : LocalClasses d) (z : Torus d) :
    regularTransfer μ dt f v L t u (torusMinusOne d * z) =
      normWeight d (-1) * regularTransfer μ dt (fun x => f (-x)) v L t u z := by
  by_cases hz : z.val.val.im ≠ 0
  · have hw : (torusMinusOne d * z).val.val.im ≠ 0 := by
      rw [torusMinusOne_mul_val, QuadraticAlgebra.im_neg]
      exact neg_ne_zero.mpr hz
    simp only [regularTransfer, ite_eq_left hz, ite_eq_left hw, orbitRep_torusMinusOne_mul,
      factor_central v L hl, groupOrbit_neg, Fintype.sum_bool]
    ring
  · have hw : ¬ (torusMinusOne d * z).val.val.im ≠ 0 := by
      rw [torusMinusOne_mul_val, QuadraticAlgebra.im_neg, neg_ne_zero]
      exact hz
    simp only [regularTransfer, ite_eq_right hz, ite_eq_right hw, mul_zero]

end Orbital

end Langlands.Endoscopy.EllipticSL2
