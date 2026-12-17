import Langlands.Endoscopy.SU21.Bruhat

/-! # The open cell in centered special unitary coordinates

The factorization and pointwise substitutions of AGIKMS §2.7, proof of Proposition 2.7.4.
-/

noncomputable section
namespace Langlands.Endoscopy.SU21

open Langlands.GroupScheme.SU3Root

universe u v

private theorem lower_eq_product {K : Type v} [Field K] (x u a d : K)
    (ha : a ≠ 0) (hd : d ≠ 0) (h : a + d = x * u) :
    !![1, 0, 0; -u, 1, 0; a, -x, 1] =
      !![d⁻¹, -a⁻¹ * x, 1; 0, a⁻¹ * d, -u; 0, 0, a] * gram K *
        !![1, -x / a, a⁻¹; 0, 1, -u / d; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp <;> first | ring1 | linear_combination h | linear_combination -h

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]

local notation "σ" => conjugation F E
local notation "ι" => fieldInvolution F E
local notation "Mat" => Matrix (Fin 3) (Fin 3) E

private theorem central_coordinate (y : TraceZero F E) (a : Eˣ) :
    (skewPart F (-y.val / ((a : E) * σ (a : E)))).val =
      -y.val / ((a : E) * σ (a : E)) := by
  simp only [skewPart, map_div₀, map_neg, bar_traceZero, neg_neg, map_mul,
    conjugation_involutive F E (a : E)]
  rw [mul_comm (σ (a : E))]
  ring

private theorem bar_pivot (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    σ (a : E) = x * σ x / 2 - y.val := by
  rw [ha, pivot, map_add, map_div₀, map_mul, map_ofNat, conjugation_involutive F E x,
    bar_traceZero]
  ring

private theorem upper_factor (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    ((m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y)).val : Mat) =
      !![(σ (a : E))⁻¹, -(a : E)⁻¹ * x, 1;
        0, (a : E)⁻¹ * σ (a : E), -σ x; 0, 0, (a : E)] := by
  have hd : σ (a : E) ≠ 0 := (barUnit ι a).ne_zero
  have hb : σ (-x * σ (a : E) / (a : E)) = -σ x * (a : E) / σ (a : E) := by
    rw [map_div₀, map_mul, map_neg, conjugation_involutive F E (a : E)]
  have hp : pivot (-x * σ (a : E) / (a : E)) (-y) = σ (a : E) := by
    rw [pivot, hb, AddSubgroup.coe_neg]
    apply Eq.trans _ (bar_pivot x y a ha).symm
    field_simp
    ring
  change (diagonal ι (barUnit ι a)⁻¹ : Mat) *
    ((n (-x * σ (a : E) / (a : E)) (-y)).val : Mat) = _
  rw [diagonal_val, n_entries, hp, hb]
  simp only [map_inv, barUnit_barUnit, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    barUnit_val, fieldInvolution_bar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp

private theorem right_pivot (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    pivot (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E)))) = (a : E)⁻¹ := by
  have hd : σ (a : E) ≠ 0 := (barUnit ι a).ne_zero
  rw [pivot, central_coordinate, map_div₀, map_neg]
  field_simp
  linear_combination -2 * bar_pivot x y a ha

private theorem factorization (x : E) (y : TraceZero F E) (a : Eˣ) (ha : (a : E) = pivot x y) :
    (w F E)⁻¹ * n x y * (w F E)⁻¹ =
      m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y) * (w F E)⁻¹ *
        n (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E)))) := by
  apply Subtype.ext
  apply Units.ext
  change (oppositeEmbedding ι (parameter x y) : Mat) =
    ((m F E (barUnit ι a)⁻¹ * n (-x * σ (a : E) / (a : E)) (-y)).val : Mat) * gram E *
      ((n (-x / (a : E)) (skewPart F (-y.val / ((a : E) * σ (a : E))))).val : Mat)
  rw [oppositeEmbedding_val, upper_factor x y a ha, n_entries, right_pivot x y a ha,
    map_div₀, map_neg]
  change !![1, 0, 0; -σ x, 1, 0; pivot x y, -x, 1] = _
  rw [← ha]
  apply lower_eq_product x (σ x) (a : E) (σ (a : E)) a.ne_zero (barUnit ι a).ne_zero
  rw [ha]
  exact (parameter x y).equation

private theorem substitutions (x : Eˣ) (y : TraceZero F E) :
    let X := substUnit x y
    let A := pivotUnit X (scaleLine X y)
    (barUnit ι A)⁻¹ = finalTorus x y ∧
    -(X : E) / (A : E) = (x : E) ∧
    -(scaleLine X y).val / ((A : E) * σ (A : E)) = -(scaleLine x y).val := by
  intro X A
  have hX : σ (X : E) * ((x : E) * (shiftUnit y : E)) = -2 := by
    simp only [X, substUnit, Units.val_div_eq_div_val, Units.val_neg, Units.val_mk0,
      barUnit_val, fieldInvolution_bar, map_div₀, map_neg, map_ofNat,
      Units.val_mul, conjugation_involutive F E ((x : E) * (shiftUnit y : E))]
    exact div_mul_cancel₀ _ (mul_ne_zero x.ne_zero (shiftUnit y).ne_zero)
  have hA : (A : E) = (X : E) * σ (X : E) * (shiftUnit y : E) / 2 := by
    change (X : E) * σ (X : E) / 2 + (X : E) * σ (X : E) / 2 * y.val =
      (X : E) * σ (X : E) * (1 + y.val) / 2
    ring
  have hxA : -(X : E) = (x : E) * (A : E) := by
    rw [hA]
    linear_combination -(X : E) / 2 * hX
  have hbar := congrArg σ hxA
  rw [map_neg, map_mul] at hbar
  refine ⟨?_, (div_eq_iff A.ne_zero).mpr hxA, ?_⟩
  · apply Units.ext
    apply Units.inv_eq_of_mul_eq_one_right
    rw [barUnit_val, fieldInvolution_bar, finalTorus, Units.val_div_eq_div_val,
      Units.val_mk0, Units.val_mul, Units.val_mul, barUnit_val, fieldInvolution_bar]
    linear_combination -hX / 2 - (x : E) * (shiftUnit y : E) / 2 * hbar
  · have hd : σ (A : E) ≠ 0 := (barUnit ι A).ne_zero
    apply (div_eq_iff (mul_ne_zero A.ne_zero hd)).mpr
    simp only [scaleLine]
    rw [← neg_neg (X : E), hxA, map_neg, map_mul]
    ring

/-- The open-cell identity and the two substitutions in AGIKMS, Proposition 2.7.4. -/
theorem bruhat (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E] :
    BruhatStatement F E := by
  intro x y
  let a := pivotUnit x y
  exact ⟨central_coordinate y a,
    ⟨-(x : E) * conjugation F E (a : E) / (a : E), -y, upper_factor (x : E) y a rfl,
      factorization (x : E) y a rfl⟩,
    substitutions x y⟩

end Langlands.Endoscopy.SU21
