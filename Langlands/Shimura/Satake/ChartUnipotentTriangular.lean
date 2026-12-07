import Langlands.Shimura.Satake.ChartUnipotentTriangularStatement
import Langlands.Shimura.Satake.ChartUnipotentCayley
import Mathlib.Tactic.NoncommRing

/-! # Leading terms for translation and the Lang map -/

noncomputable section

open NumberField IsDedekindDomain
open Langlands.Global.AdelicFunctoriality (placeAbove)
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
variable (c : UnramifiedChart σ p n)

local notation "Matrices" => MatrixProduct K p n
local notation "coords" => fun g : LocalPoints σ p => (pointUnit c.charts g : Matrices)

private theorem product_difference_depth {d : ℕ} {a b x y : Matrices}
    (ha : MatrixDepth (F := _) (n := n) 1 (a - 1))
    (hy : MatrixDepth (F := _) (n := n) 1 (y - 1))
    (hab : MatrixDepth (F := _) (n := n) d (a - b))
    (hxy : MatrixDepth (F := _) (n := n) d (x - y)) :
    MatrixDepth (F := _) (n := n) (d + 1) (a * x - b * y - (a - b + (x - y))) := by
  rw [show a * x - b * y - (a - b + (x - y)) =
    (a - b) * (y - 1) + (a - 1) * (x - y) by noncomm_ring]
  exact (hab.mul hy).add ((ha.mul hxy).mono (by omega))

private theorem depth_of_error {d : ℕ} {x y : Matrices}
    (h : MatrixDepth (F := _) (n := n) (d + 1) (x - y)) (hy : MatrixDepth d y) :
    MatrixDepth d x := by
  rw [show x = x - y + y by abel]
  exact (h.mono (by omega)).add hy

private theorem cayleyMatrix_difference {d : ℕ} {X Y : Matrices}
    (hX : MatrixDepth 1 X) (hY : MatrixDepth 1 Y)
    (hXY : MatrixDepth (F := _) (n := n) d (X - Y)) :
    MatrixDepth (F := _) (n := n) (d + 1) (cayleyMatrix X - cayleyMatrix Y - (X - Y)) := by
  have h := (upperMatrixCayley _ _).2 (1 / 2) d X Y hX hY hXY
  rw [cayleyMatrix, cayleyMatrix, add_sub_add_left_eq_sub]
  exact h

private theorem inverseSeries_difference {d : ℕ} {U V D : Matrices}
    (hU : MatrixDepth (F := _) (n := n) 1 (U - 1))
    (hV : MatrixDepth (F := _) (n := n) 1 (V - 1))
    (hD : MatrixDepth d D)
    (hUV : MatrixDepth (F := _) (n := n) (d + 1) (U - V - D)) :
    MatrixDepth (F := _) (n := n) (d + 1)
      (upperCayleySeries (-(1 / 2)) (U - 1) - upperCayleySeries (-(1 / 2)) (V - 1) - D) := by
  have h : MatrixDepth (F := _) (n := n) d (U - 1 - (V - 1)) := by
    rw [show U - 1 - (V - 1) = U - V by abel]
    exact depth_of_error hUV hD
  have hF := (upperMatrixCayley _ _).2 (-(1 / 2)) d (U - 1) (V - 1) hU hV h
  rw [show U - 1 - (V - 1) = U - V by abel] at hF
  rw [show upperCayleySeries (-(1 / 2)) (U - 1) - upperCayleySeries (-(1 / 2)) (V - 1) - D =
    (upperCayleySeries (-(1 / 2)) (U - 1) - upperCayleySeries (-(1 / 2)) (V - 1) - (U - V)) +
      (U - V - D) by abel]
  exact hF.add hUV

private theorem conj_mem_chartUnipotent (b : c.borel) {u : LocalPoints σ p}
    (hu : u ∈ chartUnipotent c) : b.1 * u * b.1⁻¹ ∈ chartUnipotent c := by
  obtain ⟨v, hv, rfl⟩ := hu
  refine ⟨b * v * b⁻¹, ?_, rfl⟩
  change c.torusProjection v = 1 at hv
  change c.torusProjection _ = 1
  simp [hv]

private def chartLang (t : c.torus) (u : chartUnipotent c) : chartUnipotent c :=
  ⟨(t⁻¹ : c.torus).1 * (u⁻¹ : chartUnipotent c).1 * t.1 * u.1,
    mul_mem (conj_mem_chartUnipotent c ⟨(t⁻¹ : c.torus).1, c.torus_le_borel (t⁻¹).2⟩
      (inv_mem u.2)) u.2⟩

/-- The chart exhibits the local algebra as finite-dimensional, so the local
points have continuous multiplication and inversion. -/
theorem chartPoints_isTopologicalGroup (c : UnramifiedChart σ p n) :
    IsTopologicalGroup (LocalPoints σ p) := by
  let w := placeAbove K p
  let F := w.1.adicCompletion K
  have : Module.Finite F (F ⊗[K] A) := Module.Finite.equiv (c.charts w).symm.toLinearEquiv
  have : Module.Finite K A := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat F
  have : Module.Finite ℚ A := Module.Finite.trans K A
  infer_instance

private theorem continuous_chartLang (t : c.torus) : Continuous (chartLang c t) := by
  have := chartPoints_isTopologicalGroup c
  apply Continuous.subtype_mk
  exact (((continuous_const.mul continuous_subtype_val.inv).mul continuous_const).mul
    continuous_subtype_val)

private theorem torus_matrix_depth (t : c.torus) : MatrixDepth 0 (coords t.1) :=
  fun w i j hij => ((c.mem_torus_iff t.1).1 t.2 w) (by intro h; subst j; omega)

private theorem adInv_depth (t : c.torus) {d : ℕ} {X : Matrices} (h : MatrixDepth d X) :
    MatrixDepth d (chartAdInv c t X) := by
  simpa only [chartAdInv, zero_add, add_zero] using
    (((torus_matrix_depth c t⁻¹).mul h).mul (torus_matrix_depth c t))

private theorem adInv_sub (t : c.torus) (X Y : Matrices) :
    chartAdInv c t (X - Y) = chartAdInv c t X - chartAdInv c t Y := by
  simp only [chartAdInv, mul_sub, sub_mul]

private theorem adInv_neg (t : c.torus) (X : Matrices) :
    chartAdInv c t (-X) = -chartAdInv c t X := by
  simp only [chartAdInv, mul_neg, neg_mul]

private theorem adInv_one (t : c.torus) : chartAdInv c t 1 = 1 := by
  simp [chartAdInv, ← Units.val_mul]

private theorem inverse_cayley_coords {e : ChartSkewUpper c ≃ₜ chartUnipotent c}
    (he : IsChartUnipotentCayley c e) (X : ChartSkewUpper c) :
    (pointUnit c.charts (e X).1⁻¹ : Matrices) = cayleyMatrix (-X.1) := by
  have hinv : coords (e X).1⁻¹ * coords (e X).1 = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  calc
    _ = (coords (e X).1⁻¹ * cayleyMatrix X.1) * cayleyMatrix (-X.1) := by
      rw [mul_assoc, cayleyMatrix_mul_neg X.2.1, mul_one]
    _ = _ := by
      rw [show cayleyMatrix X.1 = coords (e X).1 from (he.1 X).symm, hinv, one_mul]

private theorem left_translation_depth {e : ChartSkewUpper c ≃ₜ chartUnipotent c}
    (he : IsChartUnipotentCayley c e) (a : chartUnipotent c) :
    HasChartLinearPart c (fun X => e.symm (a * e X)) id := by
  intro d X Y hXY
  have hF := cayleyMatrix_difference X.2.1 Y.2.1 hXY
  have hF' := depth_of_error hF hXY
  let Z : Matrices := coords a.1
  have hZ : MatrixDepth (F := _) (n := n) 1 (Z - 1) := unipotent_sub_one_depth c a
  have hCX : (pointUnit c.charts (e X).1 : Matrices) = cayleyMatrix X.1 := he.1 X
  have hCY : (pointUnit c.charts (e Y).1 : Matrices) = cayleyMatrix Y.1 := he.1 Y
  have hP := product_difference_depth hZ (unipotent_sub_one_depth c (e Y))
    (show MatrixDepth (F := _) (n := n) d (Z - Z) by rw [sub_self]; exact MatrixDepth.zero)
    (show MatrixDepth (F := _) (n := n) d (coords (e X).1 - coords (e Y).1) from by
      dsimp only
      rw [hCX, hCY]
      exact hF')
  dsimp only at hP
  rw [sub_self, zero_add, hCX, hCY] at hP
  have h := hP.add hF
  rw [show Z * cayleyMatrix X.1 - Z * cayleyMatrix Y.1 -
      (cayleyMatrix X.1 - cayleyMatrix Y.1) +
      (cayleyMatrix X.1 - cayleyMatrix Y.1 - (X.1 - Y.1)) =
      Z * cayleyMatrix X.1 - Z * cayleyMatrix Y.1 - (X.1 - Y.1) by abel] at h
  simp only [he.2, id_eq]
  refine inverseSeries_difference (unipotent_sub_one_depth c _) (unipotent_sub_one_depth c _)
    hXY ?_
  simpa only [Subgroup.coe_mul, map_mul, Units.val_mul, hCX, hCY] using h

private theorem chartLang_depth {e : ChartSkewUpper c ≃ₜ chartUnipotent c}
    (he : IsChartUnipotentCayley c e) (t : c.torus) :
    HasChartLinearPart c (fun X => e.symm (chartLang c t (e X))) (fun X => X - chartAdInv c t X) := by
  intro d X Y hXY
  let A := chartAdInv c t (cayleyMatrix (-X.1))
  let B := chartAdInv c t (cayleyMatrix (-Y.1))
  let D := X.1 - Y.1
  have hA : MatrixDepth (F := _) (n := n) 1 (A - 1) := by
    have h := unipotent_sub_one_depth c ((e X)⁻¹)
    rw [Subgroup.coe_inv, inverse_cayley_coords c he X] at h
    simpa only [A, adInv_sub, adInv_one] using adInv_depth c t h
  have hneg : -X.1 - -Y.1 = -(X.1 - Y.1) := by abel
  have hDNeg : MatrixDepth (F := _) (n := n) d (-X.1 - -Y.1) := by
    rw [hneg]
    exact hXY.neg
  have hAB : MatrixDepth (F := _) (n := n) (d + 1) (A - B - -(chartAdInv c t D)) := by
    have h := adInv_depth c t (cayleyMatrix_difference X.2.1.neg Y.2.1.neg hDNeg)
    rw [hneg] at h
    simpa only [adInv_neg, adInv_sub, A, B, D] using h
  have hCD := cayleyMatrix_difference X.2.1 Y.2.1 hXY
  have hAT := depth_of_error hAB ((adInv_depth c t hXY).neg)
  have hCT := depth_of_error hCD hXY
  have hY : MatrixDepth (F := _) (n := n) 1 (cayleyMatrix Y.1 - 1) := by
    rw [show cayleyMatrix Y.1 = coords (e Y).1 from (he.1 Y).symm]
    exact unipotent_sub_one_depth c (e Y)
  have hprod := product_difference_depth hA hY hAT hCT
  have h := (hprod.add hAB).add hCD
  rw [show A * cayleyMatrix X.1 - B * cayleyMatrix Y.1 -
    (A - B + (cayleyMatrix X.1 - cayleyMatrix Y.1)) + (A - B - -(chartAdInv c t D)) +
    (cayleyMatrix X.1 - cayleyMatrix Y.1 - D) =
    A * cayleyMatrix X.1 - B * cayleyMatrix Y.1 - (D - chartAdInv c t D) by abel] at h
  simp only [he.2]
  refine inverseSeries_difference (unipotent_sub_one_depth c _) (unipotent_sub_one_depth c _)
    (hXY.sub (adInv_depth c t hXY)) ?_
  simpa only [chartLang, map_mul, Units.val_mul, Subgroup.coe_inv, inverse_cayley_coords c he,
    he.1, A, B, D, chartAdInv, cayleyMatrix] using h

/-- Left translation and the Lang map have the prescribed linear parts in
Cayley coordinates. -/
theorem chartUnipotentTriangular : ChartUnipotentTriangularStatement c := by
  intro e he
  exact ⟨left_translation_depth c he, fun t =>
    ⟨chartLang c t, continuous_chartLang c t, fun _ => rfl, chartLang_depth c he t⟩⟩

end Langlands.Shimura.KottwitzUnramified.Satake
