import Langlands.Global.RankinSelberg.ComplexTwoBlockLeviIwasawa
import Langlands.Representation.Archimedean.PrincipalSeriesStability
import Langlands.Representation.Archimedean.ComplexMaximalParabolicIntegration
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial

/-! # Smoothness of the block Iwasawa coordinates of `GL_N(ℂ)`

The unitary Iwasawa factor `κ̂(y)` and the upper triangular factor `b(y) = y κ̂(y)*` are smooth
functions of the invertible matrix `y`, for the real structure. Consequently a smooth function of
a diagonal block of `b(g)`, the square root of the modulus of the Levi part of `b(g)`, and a
`U(n)`-finite continuous function of `κ̂(g)` are restrictions to `GL_N(ℂ)` of functions that are
smooth on the open set of invertible matrices. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator ComplexConjugate

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockSmooth

open Langlands.Archimedean (matrixModel unitsExtension unitsExtension_val contDiffOn_unitsExtension)
open Langlands.Archimedean.ComplexGramFormula (gramExpression hatCoord)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (phaseOrth phaseOrthPart extension
  extension_eq_gramExpression contDiffOn_gramExpression)
open Langlands.Archimedean.ComplexMaximalParabolicIntegration (contDiff_entry contDiff_det)
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (leviModulus normalizedAbs)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open ComplexTwoBlockLeviIwasawa

/-- A matrix-valued function is smooth when its entries are. -/
theorem contDiffOn_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {M : E → Matrix (Fin m) (Fin n) ℂ} {s : Set E}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) s) : ContDiffOn ℝ ∞ M s := by
  let e : Matrix (Fin m) (Fin n) ℂ ≃L[ℝ] (Fin m → Fin n → ℂ) :=
    (Matrix.ofLinearEquiv ℝ).symm.toContinuousLinearEquiv
  rw [← e.comp_contDiffOn_iff]
  exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => h i j

theorem gramExpression_zero {n : ℕ} (P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ)
    (Z Y : Matrix (Fin n) (Fin n) ℂ) :
    gramExpression 0 P Z Y = MvPolynomial.eval (Sum.elim (fun ij : Fin n × Fin n => hatCoord ij.1 ij.2 Z Y)
      (fun ij : Fin n × Fin n => hatCoord ij.1 ij.2 Y Z)) P := by
  simp [gramExpression]

/-- The entries of the unitary Iwasawa factor are smooth on the invertible matrices. -/
theorem contDiffOn_phaseOrth {n : ℕ} (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y : Matrix (Fin n) (Fin n) ℂ => phaseOrth y i j) {y | IsUnit y} := by
  refine (contDiffOn_gramExpression 0 (MvPolynomial.X (Sum.inl (i, j)))).congr fun y _ => ?_
  rw [gramExpression_zero, MvPolynomial.eval_X]
  rfl

/-- The upper triangular Iwasawa factor `b(y) = y κ̂(y)*` on matrices. -/
def borelMatrix {n : ℕ} (y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  y * (phaseOrth y)ᴴ

theorem contDiffOn_borelMatrix_entry {n : ℕ} (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y : Matrix (Fin n) (Fin n) ℂ => borelMatrix y i j) {y | IsUnit y} := by
  simp only [borelMatrix, mul_apply, conjTranspose_apply]
  refine ContDiffOn.sum fun k _ => ((contDiff_entry i k).contDiffOn).mul ?_
  exact Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_phaseOrth j k)

variable {r t : ℕ}

theorem borelMatrix_val (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    borelMatrix (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) =
      ((borelPart g : Langlands.GeneralLinear (r + t + 2) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) := rfl

/-- The first diagonal block of `b(y)`. -/
def leviMatrix₁ (y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  (borelMatrix y).submatrix (fun i => blockEquiv r t (Sum.inl i)) (fun i => blockEquiv r t (Sum.inl i))

/-- The second diagonal block of `b(y)`. -/
def leviMatrix₂ (y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ :=
  (borelMatrix y).submatrix (fun j => blockEquiv r t (Sum.inr j)) (fun j => blockEquiv r t (Sum.inr j))

theorem leviMatrix₁_val (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    leviMatrix₁ (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) =
      ((levi₁ (leviPart g) : Langlands.GeneralLinear (r + 1) ℂ) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) := by
  ext i j
  change borelPart g (blockEquiv r t (Sum.inl i)) (blockEquiv r t (Sum.inl j)) =
    borelPart g ((blockShape r t).index (0 : Fin 2) i) ((blockShape r t).index (0 : Fin 2) j)
  rw [blockShape_index_zero, blockShape_index_zero]

theorem leviMatrix₂_val (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    leviMatrix₂ (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) =
      ((levi₂ (leviPart g) : Langlands.GeneralLinear (t + 1) ℂ) :
        Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ) := by
  ext i j
  change borelPart g (blockEquiv r t (Sum.inr i)) (blockEquiv r t (Sum.inr j)) =
    borelPart g ((blockShape r t).index (1 : Fin 2) i) ((blockShape r t).index (1 : Fin 2) j)
  rw [blockShape_index_one, blockShape_index_one]

theorem contDiffOn_leviMatrix₁ :
    ContDiffOn ℝ ∞ (leviMatrix₁ (r := r) (t := t)) {y | IsUnit y} :=
  contDiffOn_matrix_of_entries fun _ _ => contDiffOn_borelMatrix_entry _ _

theorem contDiffOn_leviMatrix₂ :
    ContDiffOn ℝ ∞ (leviMatrix₂ (r := r) (t := t)) {y | IsUnit y} :=
  contDiffOn_matrix_of_entries fun _ _ => contDiffOn_borelMatrix_entry _ _

theorem isUnit_leviMatrix₁ {y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ} (hy : IsUnit y) :
    IsUnit (leviMatrix₁ y) := by
  obtain ⟨g, rfl⟩ := hy
  rw [leviMatrix₁_val]
  exact Units.isUnit _

theorem isUnit_leviMatrix₂ {y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ} (hy : IsUnit y) :
    IsUnit (leviMatrix₂ y) := by
  obtain ⟨g, rfl⟩ := hy
  rw [leviMatrix₂_val]
  exact Units.isUnit _

/-- A smooth function of the first diagonal block of `b(g)`. -/
theorem contDiffOn_first {W : Langlands.GeneralLinear (r + 1) ℂ → ℂ}
    (hW : ContMDiff (matrixModel ℂ (r + 1)) 𝓘(ℝ, ℂ) ∞ W) :
    ContDiffOn ℝ ∞ (fun y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ =>
      unitsExtension W (leviMatrix₁ y)) {y | IsUnit y} :=
  (contDiffOn_unitsExtension hW).comp contDiffOn_leviMatrix₁ fun _ hy => isUnit_leviMatrix₁ hy

/-- A smooth function of the second diagonal block of `b(g)`. -/
theorem contDiffOn_second {W : Langlands.GeneralLinear (t + 1) ℂ → ℂ}
    (hW : ContMDiff (matrixModel ℂ (t + 1)) 𝓘(ℝ, ℂ) ∞ W) :
    ContDiffOn ℝ ∞ (fun y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ =>
      unitsExtension W (leviMatrix₂ y)) {y | IsUnit y} :=
  (contDiffOn_unitsExtension hW).comp contDiffOn_leviMatrix₂ fun _ hy => isUnit_leviMatrix₂ hy

theorem first_val (W : Langlands.GeneralLinear (r + 1) ℂ → ℂ)
    (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    unitsExtension W (leviMatrix₁ (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)) =
      W (levi₁ (leviPart g)) := by
  rw [leviMatrix₁_val, unitsExtension_val]

theorem second_val (W : Langlands.GeneralLinear (t + 1) ℂ → ℂ)
    (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    unitsExtension W (leviMatrix₂ (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)) =
      W (levi₂ (leviPart g)) := by
  rw [leviMatrix₂_val, unitsExtension_val]

/-! ### The square root of the modulus -/

/-- `δ_P(m(y))^(1/2) = ‖det m₁‖^(t+1) / ‖det m₂‖^(r+1)` on matrices. -/
def sqrtModulusMatrix (y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) : ℝ :=
  ‖(leviMatrix₁ y).det‖ ^ (t + 1) / ‖(leviMatrix₂ y).det‖ ^ (r + 1)

theorem sqrt_leviModulus (m : (blockShape r t).Levi ℂ) :
    Real.sqrt (leviModulus ℂ r t m) =
      ‖((levi₁ m : Langlands.GeneralLinear (r + 1) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).det‖ ^
          (t + 1) /
        ‖((levi₂ m : Langlands.GeneralLinear (t + 1) ℂ) :
          Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ).det‖ ^ (r + 1) := by
  unfold leviModulus normalizedAbs
  rw [Complex.finrank_real_complex]
  change Real.sqrt ((‖((levi₁ m : Langlands.GeneralLinear (r + 1) ℂ) :
      Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ).det‖ ^ 2) ^ (t + 1) /
    (‖((levi₂ m : Langlands.GeneralLinear (t + 1) ℂ) :
      Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ).det‖ ^ 2) ^ (r + 1)) = _
  rw [← pow_mul, ← pow_mul, mul_comm 2, mul_comm 2, pow_mul, pow_mul, ← div_pow,
    Real.sqrt_sq (by positivity)]

theorem sqrt_leviModulus_leviPart (g : Langlands.GeneralLinear (r + t + 2) ℂ) :
    Real.sqrt (leviModulus ℂ r t (leviPart g)) =
      sqrtModulusMatrix (g : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) := by
  rw [sqrt_leviModulus, sqrtModulusMatrix, leviMatrix₁_val, leviMatrix₂_val]

theorem contDiffOn_norm_det {m : ℕ} {M : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ →
      Matrix (Fin m) (Fin m) ℂ}
    (hM : ContDiffOn ℝ ∞ M {y | IsUnit y}) (hU : ∀ y, IsUnit y → IsUnit (M y)) :
    ContDiffOn ℝ ∞ (fun y => ‖(M y).det‖) {y | IsUnit y} := by
  intro y hy
  have hd : ContDiffWithinAt ℝ ∞ (fun y => (M y).det) {y | IsUnit y} y :=
    (contDiff_det.comp_contDiffOn hM) y hy
  have hne : (M y).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (hU y hy)).ne_zero
  exact (contDiffAt_norm ℝ hne).comp_contDiffWithinAt y hd

theorem contDiffOn_sqrtModulusMatrix :
    ContDiffOn ℝ ∞ (fun y : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ =>
      ((sqrtModulusMatrix y : ℝ) : ℂ)) {y | IsUnit y} := by
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
  refine ContDiffOn.div ((contDiffOn_norm_det contDiffOn_leviMatrix₁
    fun _ hy => isUnit_leviMatrix₁ hy).pow _) ((contDiffOn_norm_det contDiffOn_leviMatrix₂
      fun _ hy => isUnit_leviMatrix₂ hy).pow _) fun y hy => ?_
  have hne : (leviMatrix₂ y).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_leviMatrix₂ hy)).ne_zero
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hne)

/-! ### Finite functions of the unitary factor -/

theorem extension_zero {n : ℕ} (ψ : Matrix.unitaryGroup (Fin n) ℂ → ℂ)
    (g : Langlands.GeneralLinear n ℂ) : extension 0 ψ g = ψ (phaseOrthPart g) := by
  unfold extension
  rw [gramExpression_zero, map_one, one_mul]

/-- A continuous `U(n)`-finite function of `κ̂(g)` is the restriction of a function smooth on the
invertible matrices. -/
theorem exists_contDiffOn_profile {n : ℕ} {ψ : Matrix.unitaryGroup (Fin n) ℂ → ℂ}
    (hψ : Continuous ψ)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : Matrix.unitaryGroup (Fin n) ℂ => fun x => ψ (x * k)))) :
    ∃ Ψ : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiffOn ℝ ∞ Ψ {y | IsUnit y} ∧
      ∀ g : Langlands.GeneralLinear n ℂ, ψ (phaseOrthPart g) = Ψ g := by
  obtain ⟨P, hP⟩ := Langlands.Archimedean.UnitaryFinitePolynomial.exists_mvPolynomial_of_finiteDimensional_span
    hψ hfin
  refine ⟨fun y => gramExpression 0 P y (y.map (starRingEnd ℂ)), contDiffOn_gramExpression 0 P,
    fun g => ?_⟩
  rw [← extension_zero ψ g, extension_eq_gramExpression 0 hP]

/-- Left translates of a continuous `U(n)`-finite function are continuous and `U(n)`-finite. -/
theorem finiteDimensional_leftTranslate {n : ℕ} {ψ : Matrix.unitaryGroup (Fin n) ℂ → ℂ}
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : Matrix.unitaryGroup (Fin n) ℂ => fun x => ψ (x * k))))
    (k₀ : Matrix.unitaryGroup (Fin n) ℂ) :
    FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : Matrix.unitaryGroup (Fin n) ℂ => fun x => ψ (k₀ * (x * k)))) := by
  let T : (Matrix.unitaryGroup (Fin n) ℂ → ℂ) →ₗ[ℂ] (Matrix.unitaryGroup (Fin n) ℂ → ℂ) :=
    { toFun := fun F x => F (k₀ * x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ
    (Set.range fun k : Matrix.unitaryGroup (Fin n) ℂ => fun x => ψ (x * k))).map T) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨fun x => ψ (x * k), Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  funext x
  change ψ (k₀ * x * k) = ψ (k₀ * (x * k))
  rw [mul_assoc]

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockSmooth
