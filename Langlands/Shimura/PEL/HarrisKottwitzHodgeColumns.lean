import Langlands.Shimura.PEL.HarrisHodgeCentralTrace

/-! # The determinant on the columns of the regular Hodge module -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open NumberField Module CentralSimpleUnitaryData
open scoped TensorProduct Classical
set_option maxHeartbeats 800000

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
    (hΦ : IsCMSection E K Φ)

/-- The selected columns, each carrying one copy of the standard representation. -/
abbrev HodgeColumns := Σ i : K →+* ℂ, {j : Fin n // D.kottwitzEmbeddingSupport C hΦ i j}

/-- The Hodge coordinate isomorphism with rows grouped into columns. -/
def hodgeColumnsEquiv : D.kottwitzHodgeModule C ≃ₗ[ℂ] (HodgeColumns D C hΦ → Fin n → ℂ) :=
  (D.kottwitzHodgeCoordinateEquiv C hΦ).trans
    { toFun := fun f q r => f ⟨q.1, r, q.2⟩
      invFun := fun f q => f ⟨q.1, q.2.2⟩ q.2.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem hodgeColumnsEquiv_action (a : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] A)) (x : D.kottwitzHodgeModule C)
    (q : HodgeColumns D C hΦ) :
    hodgeColumnsEquiv D C hΦ (D.kottwitzHodgeAction C a x) q =
      Matrix.toLin' (D.kottwitzHodgeMatrixEquiv C hΦ a q.1) (hodgeColumnsEquiv D C hΦ x q) := by
  funext r
  change D.kottwitzHodgeMatrixEquiv C hΦ (a * x.val) q.1 r q.2.val = _
  rw [map_mul, Pi.mul_apply, Matrix.mul_apply, Matrix.toLin'_apply]
  rfl

theorem det_hodgeAction (a : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] A)) :
    LinearMap.det (D.kottwitzHodgeAction C a) =
      ∏ i : K →+* ℂ, (D.kottwitzHodgeMatrixEquiv C hΦ a i).det ^ D.realHodgeFunction C i := by
  let e := hodgeColumnsEquiv D C hΦ
  let f (q : HodgeColumns D C hΦ) := Matrix.toLin' (D.kottwitzHodgeMatrixEquiv C hΦ a q.1)
  have he : e.toLinearMap ∘ₗ D.kottwitzHodgeAction C a ∘ₗ e.symm.toLinearMap =
      LinearMap.pi (fun q => (f q).comp (LinearMap.proj q)) := by
    apply LinearMap.ext
    intro x
    funext q
    change hodgeColumnsEquiv D C hΦ (D.kottwitzHodgeAction C a (e.symm x)) q = f q (x q)
    rw [hodgeColumnsEquiv_action]
    change f q (e (e.symm x) q) = _
    rw [e.apply_symm_apply]
  rw [← LinearMap.det_conj _ e, he, LinearMap.det_pi]
  simp only [f, LinearMap.det_toLin']
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype,
    D.card_kottwitzEmbeddingSupport C hΦ]

include hΦ in
theorem eval_hodge_columns {I : Type*} [Fintype I] (a : I → A) (z : I → ℂ) :
    MvPolynomial.eval z (D.kottwitzHodgeDeterminant C a) =
      ∏ i : K →+* ℂ, (∑ j, z j • C.embeddingEvaluation hΦ D.totallyRealBasis i (a j)).det ^
        D.realHodgeFunction C i := by
  rw [D.eval_kottwitzHodgeDeterminant, det_hodgeAction D C hΦ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_apply]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Pi.smul_apply]
  change z j • C.embeddingMatrixEquiv hΦ D.totallyRealBasis
    ((AlgebraInvolution.baseChangeTowerEquiv ℚ ℝ ℂ A).symm _) i = _
  rw [AlgebraInvolution.baseChangeTowerEquiv_symm_tmul, one_smul,
    C.embeddingMatrixEquiv_tmul, one_smul]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
