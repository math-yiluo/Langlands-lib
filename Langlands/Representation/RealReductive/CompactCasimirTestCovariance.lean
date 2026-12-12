import Langlands.Representation.RealReductive.CartanTestWaveCovariance
import Langlands.Representation.RealReductive.Pair

/-! # Covariance of the compact Casimir and the Cartan sum of squares -/

noncomputable section

open Function Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

private theorem map_eq_self_of_mem_iff (L : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra)
    (V : Submodule ℝ R.lieAlgebra) (hV : ∀ X, L X ∈ V ↔ X ∈ V) :
    V.map L.toLinearMap = V := by
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (hV X).2 hX
  · intro hY
    exact ⟨L.symm Y, (hV _).1 (by simpa only [L.apply_symm_apply] using hY), L.apply_symm_apply _⟩

private theorem sum_bilin_map_eq_of_preserves
    {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra) (hL : ∀ X Y, B.form (L X) (L Y) = B.form X Y)
    (V : Submodule ℝ R.lieAlgebra) (hV : ∀ X, L X ∈ V ↔ X ∈ V)
    (e : Module.Basis ι ℝ V) (s : ℝ) (hs : s * s = 1)
    (he : ∀ i j, B.form (e i) (e j) = if i = j then s else 0)
    (Φ : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra →ₗ[ℝ] E) :
    ∑ i, Φ (L (e i)) (L (e i)) = ∑ i, Φ (e i) (e i) := by
  let L' := L.ofSubmodules V V (map_eq_self_of_mem_iff L V hV)
  let e' := e.map L'
  let Φ' := Φ.compl₁₂ V.subtype V.subtype
  have he' (i j : ι) : B.form.restrict V (e' i) (e' j) = if i = j then s else 0 := by
    change B.form (L (e i)) (L (e j)) = _
    rw [hL, he]
  have h := Langlands.CasimirTensor.sum_smul_bilin_eq_of_adapted
    (B.isSymm.restrict V) he' (fun _ => hs)
    (show ∀ i j, B.form.restrict V (e i) (e j) = if i = j then s else 0 from he) (fun _ => hs) Φ'
  change (∑ i, s • Φ (L (e i)) (L (e i))) = ∑ i, s • Φ (e i) (e i) at h
  have h' := congrArg (fun x : E => s • x) h
  simpa only [Finset.smul_sum, smul_smul, hs, one_smul] using h'

private theorem sum_bilin_map_compactBasis
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra) (hL : ∀ X Y, B.form (L X) (L Y) = B.form X Y)
    (hK : ∀ X, L X ∈ R.realKAlgebra ↔ X ∈ R.realKAlgebra)
    (Φ : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra →ₗ[ℝ] E) :
    ∑ i, Φ (L (B.compactBasis i)) (L (B.compactBasis i)) =
      ∑ i, Φ (B.compactBasis i) (B.compactBasis i) :=
  B.sum_bilin_map_eq_of_preserves L hL R.realKAlgebra.toSubmodule hK B.compactBasis (-1)
    (by norm_num) B.form_compactBasis Φ

private theorem sum_bilin_map_sumOfSquaresDirection
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra) (hL : ∀ X Y, B.form (L X) (L Y) = B.form X Y)
    (hK : ∀ X, L X ∈ R.realKAlgebra ↔ X ∈ R.realKAlgebra)
    (Φ : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra →ₗ[ℝ] E) :
    ∑ i, Φ (L (B.sumOfSquaresDirection i)) (L (B.sumOfSquaresDirection i)) =
      ∑ i, Φ (B.sumOfSquaresDirection i) (B.sumOfSquaresDirection i) := by
  have hH (X : R.lieAlgebra) : L X ∈ B.horizontalSubspace ↔ X ∈ B.horizontalSubspace := by
    simp only [horizontalSubspace, LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun hx Y hy => ?_, fun hx Y hy => ?_⟩
    · rw [← hL Y X]
      exact hx (L Y) ((hK Y).2 hy)
    · have hy' : Y ∈ R.realKAlgebra := hy
      have hY : L.symm Y ∈ R.realKAlgebra := (hK _).1 (by simpa only [L.apply_symm_apply] using hy')
      rw [← L.apply_symm_apply Y, hL]
      exact hx (L.symm Y) hY
  simp only [Fintype.sum_sum_type, sumOfSquaresDirection, Sum.elim_inl, Sum.elim_inr,
    B.sum_bilin_map_eq_of_preserves L hL B.horizontalSubspace hH B.horizontalBasis 1
      (by norm_num) B.form_horizontalBasis Φ, B.sum_bilin_map_compactBasis L hL hK Φ]

/-- Invariant differentiation by the compact Casimir on smooth test functions. -/
def compactCasimirTestAction : Module.End ℂ R.smoothTestFunctions :=
  R.envelopingTestAction B.compactCasimir

theorem compactCasimirTestAction_apply (f : R.smoothTestFunctions) :
    B.compactCasimirTestAction f = ∑ i, R.invariantTestDerivative (B.compactBasis i)
      (R.invariantTestDerivative (B.compactBasis i) f) := by
  simp only [compactCasimirTestAction, compactCasimir, invariantTestDerivative,
    map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply]

theorem sumOfSquaresTestAction_eq_casimir_add_two {N : ℕ}
    {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ} (hY : B.IsAdaptedBasis Y s) :
    B.sumOfSquaresTestAction = R.envelopingTestAction (R.casimir Y s) +
      2 • B.compactCasimirTestAction := by
  rw [sumOfSquaresTestAction, ← B.casimir_add_two_smul_compactCasimir hY, map_add, map_nsmul,
    compactCasimirTestAction]

private def directionTestLinear : R.lieAlgebra →ₗ[ℝ] Module.End ℂ R.smoothTestFunctions :=
  (LinearMap.restrictScalars ℝ
    (R.envelopingTestAction.toLinearMap.comp (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap)).comp
      (TensorProduct.mk ℝ ℂ R.lieAlgebra 1)

private def directionTestProduct (f : R.smoothTestFunctions) (g : G) :
    R.lieAlgebra →ₗ[ℝ] R.lieAlgebra →ₗ[ℝ] ℂ :=
  let ev : Module.End ℂ R.smoothTestFunctions →ₗ[ℝ] ℂ :=
    { toFun := fun T => (T f : G → ℂ) g
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  ((LinearMap.mul ℝ (Module.End ℂ R.smoothTestFunctions)).compl₁₂
    (directionTestLinear (R := R)) (directionTestLinear (R := R))).compr₂ ev

private theorem directionTestProduct_apply
    (f : R.smoothTestFunctions) (g : G) (X Y : R.lieAlgebra) :
    directionTestProduct f g X Y =
      (R.invariantTestDerivative X (R.invariantTestDerivative Y f) : G → ℂ) g :=
  rfl

theorem compactCasimirTestAction_intertwine
    (L : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra) (hL : ∀ X Y, B.form (L X) (L Y) = B.form X Y)
    (hK : ∀ X, L X ∈ R.realKAlgebra ↔ X ∈ R.realKAlgebra)
    (T : Module.End ℂ R.smoothTestFunctions)
    (hT : ∀ X f, T (R.invariantTestDerivative X f) = R.invariantTestDerivative (L X) (T f))
    (f : R.smoothTestFunctions) :
    B.compactCasimirTestAction (T f) = T (B.compactCasimirTestAction f) := by
  apply Subtype.ext
  funext g
  have h := B.sum_bilin_map_compactBasis L hL hK (directionTestProduct (T f) g)
  simpa only [compactCasimirTestAction_apply, map_sum, hT, Submodule.coe_sum, Finset.sum_apply,
    directionTestProduct_apply] using h.symm

theorem sumOfSquaresTestAction_intertwine
    (L : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra) (hL : ∀ X Y, B.form (L X) (L Y) = B.form X Y)
    (hK : ∀ X, L X ∈ R.realKAlgebra ↔ X ∈ R.realKAlgebra)
    (T : Module.End ℂ R.smoothTestFunctions)
    (hT : ∀ X f, T (R.invariantTestDerivative X f) = R.invariantTestDerivative (L X) (T f))
    (f : R.smoothTestFunctions) :
    B.sumOfSquaresTestAction (T f) = T (B.sumOfSquaresTestAction f) := by
  apply Subtype.ext
  funext g
  have h := B.sum_bilin_map_sumOfSquaresDirection L hL hK (directionTestProduct (T f) g)
  simpa only [sumOfSquaresTestAction_apply, map_sum, hT, Submodule.coe_sum, Finset.sum_apply,
    directionTestProduct_apply] using h.symm

private theorem maximalCompactAdjoint_mem_iff (k : R.maximalCompact) (X : R.lieAlgebra) :
    R.maximalCompactAdjoint k X ∈ R.realKAlgebra ↔ X ∈ R.realKAlgebra := by
  refine ⟨fun h => ?_, R.maximalCompactAdjoint_mem_realKAlgebra k⟩
  have h' := R.maximalCompactAdjoint_mem_realKAlgebra k⁻¹ h
  have he : R.maximalCompactAdjoint k⁻¹ (R.maximalCompactAdjoint k X) = X := by
    change (R.maximalCompactAdjoint k⁻¹ * R.maximalCompactAdjoint k) X = X
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  exact he ▸ h'

private theorem invariantTestDerivative_intertwine_rightCompact (k : R.maximalCompact)
    (X : R.lieAlgebra) (f : R.smoothTestFunctions) :
    R.rightTranslateTest k (R.invariantTestDerivative X f) =
      R.invariantTestDerivative (R.maximalCompactAdjoint k X) (R.rightTranslateTest k f) := by
  have h := DFunLike.congr_fun
    (R.rightTranslateTest_mul_envelopingTestAction_ι k ((1 : ℂ) ⊗ₜ[ℝ] X)) f
  rw [R.complexAdjoint_tmul] at h
  exact h

theorem compactCasimirTestAction_rightTranslate (k : R.maximalCompact) (f : R.smoothTestFunctions) :
    B.compactCasimirTestAction (R.rightTranslateTest k f) =
      R.rightTranslateTest k (B.compactCasimirTestAction f) :=
  B.compactCasimirTestAction_intertwine (R.maximalCompactAdjoint k) (B.adjoint_invariant k)
    (maximalCompactAdjoint_mem_iff k) _ (invariantTestDerivative_intertwine_rightCompact k) f

theorem sumOfSquaresTestAction_rightTranslate (k : R.maximalCompact) (f : R.smoothTestFunctions) :
    B.sumOfSquaresTestAction (R.rightTranslateTest k f) =
      R.rightTranslateTest k (B.sumOfSquaresTestAction f) :=
  B.sumOfSquaresTestAction_intertwine (R.maximalCompactAdjoint k) (B.adjoint_invariant k)
    (maximalCompactAdjoint_mem_iff k) _ (invariantTestDerivative_intertwine_rightCompact k) f

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.Regular]
  [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]

local notation "j" => R.smoothTestToL2 μ

omit [μ.IsOpenPosMeasure] in
theorem inner_compactCasimirTestAction_eq_neg_sum (f g : R.smoothTestFunctions) :
    ⟪j (B.compactCasimirTestAction f), j g⟫_ℂ =
      -∑ i, ⟪j (R.invariantTestDerivative (B.compactBasis i) f),
        j (R.invariantTestDerivative (B.compactBasis i) g)⟫_ℂ := by
  rw [B.compactCasimirTestAction_apply, map_sum, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact R.inner_invariantTestDerivative μ (B.compactBasis i)
    (R.invariantTestDerivative (B.compactBasis i) f) g

omit [μ.IsOpenPosMeasure] in
theorem inner_compactCasimirTestAction (f g : R.smoothTestFunctions) :
    ⟪j (B.compactCasimirTestAction f), j g⟫_ℂ = ⟪j f, j (B.compactCasimirTestAction g)⟫_ℂ := by
  rw [B.inner_compactCasimirTestAction_eq_neg_sum μ, B.compactCasimirTestAction_apply, map_sum,
    inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := R.inner_invariantTestDerivative μ (B.compactBasis i) f
    (R.invariantTestDerivative (B.compactBasis i) g)
  rw [h, neg_neg]

omit [μ.IsOpenPosMeasure] in
theorem re_inner_compactCasimirTestAction_nonpos (f : R.smoothTestFunctions) :
    RCLike.re ⟪j (B.compactCasimirTestAction f), j f⟫_ℂ ≤ 0 := by
  rw [B.inner_compactCasimirTestAction_eq_neg_sum μ, map_neg, map_sum, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => inner_self_nonneg

theorem cartanTestResolvent_commute_rightCompact (k : R.maximalCompact) :
    Commute (B.cartanTestResolvent μ) (rightTranslateL2 μ (k : G)).toLinearIsometry.toContinuousLinearMap :=
  B.cartanTestResolvent_commute_of_testEquiv μ _ (R.rightTranslateSmoothTestEquiv k)
    (R.smoothTestToL2_rightTranslateSmoothTestEquiv μ k) (B.sumOfSquaresTestAction_rightTranslate k)

theorem cartanTestWaveAverage_commute_rightCompact (k : R.maximalCompact) (b : ℝ)
    {a : ℝ → ℂ} (ha : Continuous a) (hc : HasCompactSupport a) :
    Commute (B.cartanTestWaveAverage μ b a ha hc)
      (rightTranslateL2 μ (k : G)).toLinearIsometry.toContinuousLinearMap :=
  Langlands.Analysis.ResolventWave.average_commute _ _ b ha hc
    (B.cartanTestResolvent_commute_rightCompact μ k)

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
