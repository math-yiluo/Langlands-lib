import Langlands.Shimura.Satake.ChartSkewHeightStatement

/-! # Splitting the skew matrices by height -/

noncomputable section

open NumberField IsDedekindDomain
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
variable [IsScalarTower E K A]

local notation "Matrices" => MatrixProduct K p n

variable (c : UnramifiedChart σ p n)

/-- Projection to a single height commutes with the involution. -/
theorem chartHeightProject_involution (d : Fin n) (X : Matrices) :
    chartHeightProject d (transportedInvolution σ c.charts X) =
      transportedInvolution σ c.charts (chartHeightProject d X) := by
  funext w i j
  have hrev : (Fin.rev i).val = (Fin.rev j).val + d.val + 1 ↔
      j.val = i.val + d.val + 1 := by
    simp only [Fin.val_rev]
    omega
  simp only [chartHeightProject_apply, c.involution_eq, hrev]
  split <;> simp

private def splitHeight (X : ChartSkewUpper c) (d : Fin n) : chartSkewHeight c d :=
  ⟨chartHeightProject d X.1, (mem_chartSkewHeight d _).2
    ⟨fun _ _ _ h => ite_eq_right h, by
      rw [← chartHeightProject_involution, X.2.2, map_neg]⟩⟩

private theorem block_depth (d : Fin n) (X : chartSkewHeight c d) :
    MatrixDepth 1 X.1 :=
  fun w i j h => (mem_chartSkewHeight d _).1 X.2 |>.1 w i j (by omega)

private def assembleHeight (X : ∀ d : Fin n, chartSkewHeight c d) : ChartSkewUpper c :=
  ⟨∑ d, (X d).1, MatrixDepth.sum _ _ fun d _ => block_depth c d (X d), by
    change chartInvolutionLinear c (∑ d, (X d).1) = _
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    exact fun d _ => (mem_chartSkewHeight d _).1 (X d).2 |>.2⟩

private theorem assemble_split (X : ChartSkewUpper c) : assembleHeight c (splitHeight c X) = X := by
  apply Subtype.ext
  funext w i j
  simp only [assembleHeight, splitHeight, Finset.sum_apply, Matrix.sum_apply,
    chartHeightProject_apply]
  by_cases hij : i.val < j.val
  · let d : Fin n := ⟨j.val - i.val - 1, by omega⟩
    rw [Finset.sum_eq_single d]
    · exact ite_eq_left (by dsimp [d]; omega)
    · intro k _ hne
      exact ite_eq_right fun hk => hne (Fin.ext (by dsimp [d]; omega))
    · exact fun h => (h (Finset.mem_univ _)).elim
  · have hzero := X.2.1 w i j (by omega)
    simp [hzero]

private theorem split_assemble (X : ∀ d : Fin n, chartSkewHeight c d) :
    splitHeight c (assembleHeight c X) = X := by
  funext d
  apply Subtype.ext
  funext w i j
  simp only [splitHeight, chartHeightProject_apply, assembleHeight, Finset.sum_apply,
    Matrix.sum_apply]
  by_cases hij : j.val = i.val + d.val + 1
  · rw [ite_eq_left hij, Finset.sum_eq_single d]
    · exact fun k _ hne => (mem_chartSkewHeight k _).1 (X k).2 |>.1 w i j
        (fun hk => hne (Fin.ext (by omega)))
    · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hij, (mem_chartSkewHeight d _).1 (X d).2 |>.1 w i j hij]

private theorem continuous_project (d : Fin n) :
    Continuous (chartHeightProject d : Matrices → Matrices) := by
  refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hij : j.val = i.val + d.val + 1
  · simpa only [chartHeightProject_apply, ite_eq_left hij, Function.comp_def] using
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply w))
  · simpa only [chartHeightProject_apply, ite_eq_right hij] using
      (continuous_const : Continuous fun _ : Matrices => (0 : w.1.adicCompletion K))

private def heightHomeomorph : ChartSkewUpper c ≃ₜ (∀ d : Fin n, chartSkewHeight c d) where
  toFun := splitHeight c
  invFun := assembleHeight c
  left_inv := assemble_split c
  right_inv := split_assemble c
  continuous_toFun := continuous_pi fun d =>
    ((continuous_project (K := K) (p := p) d).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_finsetSum _ fun d _ =>
    continuous_subtype_val.comp (continuous_apply d)).subtype_mk _

/-- The positive height blocks give product coordinates and detect the depth of differences. -/
theorem chartSkewHeightDecomposition : ChartSkewHeightStatement c := by
  refine ⟨heightHomeomorph c, fun _ _ => rfl, fun X Y d => ⟨?_, ?_⟩⟩
  · intro h w i j hij
    change X.1 w i j - Y.1 w i j = 0
    by_cases hlt : i.val < j.val
    · let k : Fin n := ⟨j.val - i.val - 1, by omega⟩
      have hk : k < d := by change k.val < d.val; dsimp [k]; omega
      have hentry := congrArg (fun z : chartSkewHeight c k => z.1 w i j) (h k hk)
      change chartHeightProject k X.1 w i j = chartHeightProject k Y.1 w i j at hentry
      have hheight : j.val = i.val + k.val + 1 := by dsimp [k]; omega
      simp only [chartHeightProject_apply, ite_eq_left hheight] at hentry
      exact sub_eq_zero.mpr hentry
    · rw [X.2.1 w i j (by omega), Y.2.1 w i j (by omega), sub_zero]
  · intro h k hk
    apply Subtype.ext
    funext w i j
    change chartHeightProject k X.1 w i j = chartHeightProject k Y.1 w i j
    simp only [chartHeightProject_apply]
    split
    · exact sub_eq_zero.mp (h w i j (by have := Fin.lt_def.mp hk; omega))
    · rfl

end Langlands.Shimura.KottwitzUnramified.Satake
