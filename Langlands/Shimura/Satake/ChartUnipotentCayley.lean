import Langlands.Shimura.Satake.ChartUnipotentCayleyStatement
import Langlands.Shimura.Satake.ChartUnipotent
import Langlands.Shimura.Satake.UpperMatrixCayley
import Mathlib.Tactic.NormNum

/-! # The unipotent Cayley homeomorphism -/

noncomputable section

open NumberField IsDedekindDomain
open scoped BigOperators TensorProduct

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
local notation "θ" => transportedInvolution σ c.charts

private local instance : TopologicalSpace (p.adicCompletion ℚ ⊗[ℚ] A) :=
  moduleTopology (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A)

private def involutionAddHom : Matrices →+ Matrices where
  toFun := θ
  map_zero' := by
    funext w i j
    simp [c.involution_eq]
  map_add' X Y := by
    funext w i j
    simp [c.involution_eq]

private theorem involution_smul (r : ℚ) (X : Matrices) : θ (r • X) = r • θ X := by
  funext w i j
  simp only [c.involution_eq, Pi.smul_apply, Matrix.smul_apply]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap]

private theorem involution_pow (X : Matrices) (k : ℕ) : θ (X ^ k) = θ X ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using chart_involution_one c
  | succ k ih => rw [pow_succ, chart_involution_mul, ih, ← pow_succ']

private theorem involution_series (r : ℚ) (X : Matrices) :
    θ (upperCayleySeries r X) = upperCayleySeries r (θ X) := by
  have hsum : θ (upperGeometricSum (r • X)) = upperGeometricSum (r • θ X) := by
    unfold upperGeometricSum
    change involutionAddHom c (∑ k ∈ Finset.range (n + 1), (r • X) ^ k) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change θ ((r • X) ^ k) = (r • θ X) ^ k
    rw [involution_pow, involution_smul]
  have hcomm : Commute (θ X) (upperGeometricSum (r • θ X)) :=
    Commute.sum_right _ _ _ fun k _ => ((Commute.refl (θ X)).smul_right r).pow_right k
  rw [upperCayleySeries, chart_involution_mul, hsum, upperCayleySeries, hcomm.eq]

private theorem involution_depth {d : ℕ} {X : Matrices} (hX : MatrixDepth d X) :
    MatrixDepth d (θ X) := by
  intro w i j hij
  rw [c.involution_eq, hX _ _ _ (by simp only [Fin.val_rev]; omega), map_zero]

/-- The matrix of a Cayley point in strictly upper triangular coordinates. -/
def cayleyMatrix (X : Matrices) : Matrices :=
  1 + upperCayleySeries (1 / 2) X

private theorem cayleyMatrix_rel {X : Matrices} (hX : MatrixDepth 1 X) :
    cayleyMatrix X * (1 - (1 / 2 : ℚ) • X) = 1 + (1 / 2 : ℚ) • X := by
  have hhalf : (1 / 2 : ℚ) • X + (1 / 2 : ℚ) • X = X := by
    rw [← add_smul, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, one_smul]
  rw [cayleyMatrix, add_mul, one_mul, ((upperMatrixCayley _ _).1 _ _ hX).2.1]
  calc
    _ = 1 + (X - (1 / 2 : ℚ) • X) := by abel
    _ = _ := congrArg (1 + ·) (sub_eq_of_eq_add hhalf.symm)

/-- Negating the strictly upper triangular coordinate inverts its Cayley matrix. -/
theorem cayleyMatrix_mul_neg {X : Matrices} (hX : MatrixDepth 1 X) :
    cayleyMatrix X * cayleyMatrix (-X) = 1 := by
  have hrel := cayleyMatrix_rel hX.neg
  rw [smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hrel
  have hscaled : MatrixDepth 1 ((1 / 2 : ℚ) • (-X) : Matrices) := by
    intro w i j hij
    simp only [Pi.smul_apply, Matrix.smul_apply, Pi.neg_apply, Matrix.neg_apply,
      hX w i j hij, neg_zero, Algebra.smul_def, mul_zero]
  have hinv : (1 + (1 / 2 : ℚ) • X) * upperGeometricSum ((1 / 2 : ℚ) • (-X)) = 1 := by
    rw [show (1 + (1 / 2 : ℚ) • X) = 1 - (1 / 2 : ℚ) • (-X) by
      rw [smul_neg, sub_neg_eq_add]]
    exact one_sub_mul_upperGeometricSum hscaled
  calc
    _ = (cayleyMatrix X * cayleyMatrix (-X)) *
        ((1 + (1 / 2 : ℚ) • X) * upperGeometricSum ((1 / 2 : ℚ) • (-X))) := by
      rw [hinv, mul_one]
    _ = (1 + (1 / 2 : ℚ) • X) * upperGeometricSum ((1 / 2 : ℚ) • (-X)) := by
      rw [← mul_assoc, mul_assoc (cayleyMatrix X), hrel, cayleyMatrix_rel hX]
    _ = 1 := hinv

private theorem involution_cayleyMatrix (X : Matrices) : θ (cayleyMatrix X) = cayleyMatrix (θ X) := by
  change involutionAddHom c (1 + upperCayleySeries (1 / 2) X) = _
  rw [map_add]
  exact congrArg₂ (· + ·) (chart_involution_one c) (involution_series c _ X)

private theorem cayleyMatrix_coordinate {X : Matrices} (hX : MatrixDepth 1 X) :
    upperCayleySeries (-(1 / 2)) (cayleyMatrix X - 1) = X := by
  simpa only [cayleyMatrix, add_sub_cancel_left] using ((upperMatrixCayley _ _).1 (1 / 2) X hX).2.2

private theorem cayleyMatrix_of_coordinate {U : Matrices}
    (hU : MatrixDepth (F := _) (n := n) 1 (U - 1)) :
    cayleyMatrix (upperCayleySeries (-(1 / 2)) (U - 1)) = U := by
  have h : upperCayleySeries (1 / 2) (upperCayleySeries (-(1 / 2)) (U - 1)) = U - 1 := by
    simpa only [neg_neg] using ((upperMatrixCayley _ _).1 (-(1 / 2)) (U - 1) hU).2.2
  rw [cayleyMatrix, h]
  abel

private def cayleyUnit (X : ChartSkewUpper c) : Matricesˣ where
  val := cayleyMatrix X.1
  inv := cayleyMatrix (-X.1)
  val_inv := cayleyMatrix_mul_neg X.2.1
  inv_val := by simpa only [neg_neg] using cayleyMatrix_mul_neg X.2.1.neg

private def unipotentOfMatrix (X : ChartSkewUpper c) : chartUnipotent c := by
  let U := cayleyUnit c X
  have hU : (U : Matrices) * θ (U : Matrices) =
      chartEquiv c.charts (algebraMap (p.adicCompletion ℚ) (p.adicCompletion ℚ ⊗[ℚ] A) 1) := by
    change cayleyMatrix X.1 * θ (cayleyMatrix X.1) = _
    rw [involution_cayleyMatrix, X.2.2, cayleyMatrix_mul_neg X.2.1, map_one, map_one]
  let g := mkPoint (σ := σ) c.charts U 1 hU
  have hg : (pointUnit c.charts g : Matrices) = cayleyMatrix X.1 :=
    congrArg Units.val (pointUnit_mkPoint c.charts U 1 hU)
  have hF := ((upperMatrixCayley _ _).1 (1 / 2) X.1 X.2.1).1
  refine ⟨g, (mem_chartUnipotent c g).2 ⟨?_, mkPoint_multiplier _ _ _ _, ?_⟩⟩
  · intro w i j hij
    change j < i at hij
    rw [hg, cayleyMatrix, Pi.add_apply, Matrix.add_apply, hF w i j (by omega)]
    simp [ne_of_gt hij]
  · intro w i
    rw [hg, cayleyMatrix, Pi.add_apply, Matrix.add_apply, hF w i i (by omega)]
    simp

private theorem unipotentOfMatrix_coords (X : ChartSkewUpper c) :
    (pointUnit c.charts (unipotentOfMatrix c X).1 : Matrices) = cayleyMatrix X.1 := by
  unfold unipotentOfMatrix
  dsimp only
  rw [pointUnit_mkPoint]
  rfl

/-- The matrix of a unipotent point differs from the identity by a strictly
upper triangular matrix. -/
theorem unipotent_sub_one_depth (u : chartUnipotent c) :
    MatrixDepth 1 ((pointUnit c.charts u.1 : Matrices) - 1) := by
  obtain ⟨hb, -, hd⟩ := (mem_chartUnipotent c u.1).1 u.2
  intro w i j hij
  by_cases he : j = i
  · subst j
    simp [hd]
  · have hlt : j < i := by omega
    simp [show (pointUnit c.charts u.1 : Matrices) w i j = 0 from hb w hlt, Ne.symm he]

private def matrixOfUnipotent (u : chartUnipotent c) : ChartSkewUpper c := by
  let U : Matrices := pointUnit c.charts u.1
  let X := upperCayleySeries (-(1 / 2)) (U - 1)
  have hdepth := unipotent_sub_one_depth c u
  have hX : MatrixDepth 1 X := ((upperMatrixCayley _ _).1 (-(1 / 2)) (U - 1) hdepth).1
  have hC : cayleyMatrix X = U := cayleyMatrix_of_coordinate hdepth
  have hθ : U * θ U = 1 := by
    have hmu := ((mem_chartUnipotent c u.1).1 u.2).2.1
    simpa only [U, hmu, Units.val_one, map_one] using pointUnit_similitude c.charts u.1
  have hU : θ U = cayleyMatrix (-X) := by
    have hCinv : cayleyMatrix (-X) * cayleyMatrix X = 1 := by
      simpa only [neg_neg] using cayleyMatrix_mul_neg hX.neg
    calc
      _ = (cayleyMatrix (-X) * U) * θ U := by rw [← hC, hCinv, one_mul]
      _ = _ := by rw [mul_assoc, hθ, mul_one]
  refine ⟨X, hX, ?_⟩
  have h := calc
    cayleyMatrix (θ X) = θ U := by rw [← involution_cayleyMatrix, hC]
    _ = cayleyMatrix (-X) := hU
  rw [← cayleyMatrix_coordinate (involution_depth c hX), h, cayleyMatrix_coordinate hX.neg]

private theorem continuous_cayleySeries {T : Type*} [TopologicalSpace T] (r : ℚ)
    {f : T → Matrices} (hf : Continuous f) :
    Continuous (fun t => upperCayleySeries r (f t)) := by
  unfold upperCayleySeries upperGeometricSum
  exact hf.mul (continuous_finsetSum _ fun k _ => (hf.const_smul r).pow k)

private theorem continuous_cayleyUnit : Continuous (cayleyUnit c) := by
  apply Units.continuous_iff.mpr
  exact ⟨continuous_const.add (continuous_cayleySeries _ continuous_subtype_val),
    continuous_const.add (continuous_cayleySeries _ continuous_subtype_val.neg)⟩

/-- The polynomial Cayley homeomorphism with the chart unipotent subgroup. -/
def chartUnipotentCayley : ChartSkewUpper c ≃ₜ chartUnipotent c where
  toFun := unipotentOfMatrix c
  invFun := matrixOfUnipotent c
  left_inv X := by
    apply Subtype.ext
    change upperCayleySeries (-(1 / 2))
      ((pointUnit c.charts (unipotentOfMatrix c X).1 : Matrices) - 1) = X.1
    rw [unipotentOfMatrix_coords, cayleyMatrix_coordinate X.2.1]
  right_inv u := by
    apply Subtype.ext
    apply points_ext c.charts
    · rw [unipotentOfMatrix_coords]
      exact cayleyMatrix_of_coordinate (unipotent_sub_one_depth c u)
    · exact ((mem_chartUnipotent c u.1).1 u.2).2.1.symm
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((Continuous.units_map (chartEquiv c.charts).symm.toMonoidHom
      (chartHomeomorph c.charts).symm.continuous).comp
        (continuous_cayleyUnit c)).prodMk continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_cayleySeries _ ((Units.continuous_val.comp
      ((continuous_pointUnit σ c.charts).comp continuous_subtype_val)).sub continuous_const)

theorem chartUnipotentCayleyStatement : ChartUnipotentCayleyStatement c :=
  ⟨chartUnipotentCayley c, unipotentOfMatrix_coords c, fun _ => rfl⟩

end Langlands.Shimura.KottwitzUnramified.Satake
