import Langlands.Representation.RealReductive.Bridge.HarrisNormOneHermitianGradingStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeProof
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentLieMatrices
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact

/-! # Construction of the Hermitian grading on the Harris norm-one realization -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal
open SimilitudeAmbient

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "R∞" => harrisSimilitude D C
local notation "R°" => (R∞).identityComponent
local notation "S°" => (R°).zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "S" => harrisNormOneRealReductive D C
local notation "B" => SimilitudeAmbient A
local notation "I" => (E →+* ℝ)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "mat" => harrisAmbientMatrices D C
local notation "J" => (harrisSignature (n := n) (d := C.distinguished))
local notation "Hₘ" => (fun τ : I => Matrix.diagonal (harrisNormOneGradingDiagonal D C τ))
local notation "rankAlternative" => (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)

variable [Module.Finite ℚ A]

private def normOneIdentityEquiv (hr : rankAlternative) : (R∞).zeroGroup ≃* (R°).zeroGroup :=
  ((normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)).symm.toMulEquiv.trans
    (MulEquiv.subgroupCongr (normOne_eq_multiplier_ker_of_rank D C hr))).trans
      (harrisIdentityComponentZeroGroupEquiv D C).symm.toMulEquiv

private theorem toUnits_normOneIdentityEquiv (hr : rankAlternative) (g : (R∞).zeroGroup) :
    (S°).toUnits (normOneIdentityEquiv D C hr g) = (S).toUnits g := rfl

private theorem normOneLieAlgebra_eq (hr : rankAlternative) : (S).lieAlgebra = (S°).lieAlgebra := by
  ext X
  let e := normOneIdentityEquiv D C hr
  rw [(S).mem_lieAlgebra, (S°).mem_lieAlgebra]
  refine forall_congr' fun t => ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    exact ⟨e g, (congrArg Units.val (toUnits_normOneIdentityEquiv D C hr g)).trans hg⟩
  · rintro ⟨g, hg⟩
    refine ⟨e.symm g, ?_⟩
    rw [← toUnits_normOneIdentityEquiv D C hr (e.symm g), show normOneIdentityEquiv D C hr
      (e.symm g) = g from e.apply_symm_apply g]
    exact hg

private def complexifyLieCongr {L₁ L₂ : LieSubalgebra ℝ B} (h : L₁ = L₂) :
    (ℂ ⊗[ℝ] L₁) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L₂) := by
  subst L₂
  exact LieEquiv.refl

omit [Module.Finite ℚ A] in
private theorem complexifyLieCongr_tmul {L₁ L₂ : LieSubalgebra ℝ B} (h : L₁ = L₂)
    (z : ℂ) (X : L₁) :
    complexifyLieCongr h (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] (⟨X.val, h ▸ X.prop⟩ : L₂) := by
  subst L₂
  rfl

private def normOneMatrixEquiv (hr : rankAlternative) : (S).complexLieAlgebra ≃ₗ⁅ℂ⁆ M :=
  (complexifyLieCongr (normOneLieAlgebra_eq D C hr)).trans
    (harrisIdentityComponentComplexLieEquiv D C)

private theorem normOneMatrixEquiv_tmul (hr : rankAlternative) (z : ℂ) (X : (S).lieAlgebra) :
    normOneMatrixEquiv D C hr (z ⊗ₜ[ℝ] X) = z • mat (X : B) := by
  rw [normOneMatrixEquiv, LieEquiv.trans_apply, complexifyLieCongr_tmul,
    harrisIdentityComponentComplexLieEquiv_tmul]

private theorem normOneMatrixEquiv_adjoint (hr : rankAlternative) (g : (R∞).zeroGroup)
    (X : (S).complexLieAlgebra) :
    normOneMatrixEquiv D C hr ((S).complexAdjoint g X) =
      pointMatrices D C g.val * normOneMatrixEquiv D C hr X * pointMatrices D C g⁻¹.val := by
  have hg (x : (R∞).zeroGroup) : mat ((S).toUnits x : B) = pointMatrices D C x.val := by
    rw [← toUnits_normOneIdentityEquiv D C hr x, harrisIdentityComponent_toUnits_matrices]
    rfl
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [RealReductiveGroup.complexAdjoint_tmul, normOneMatrixEquiv_tmul, normOneMatrixEquiv_tmul]
    change z • mat (((S).toUnits g : B) * X.val * ((S).toUnits g⁻¹ : B)) = _
    rw [map_mul, map_mul, hg, hg, mul_smul_comm, smul_mul_assoc]
  | add X Y hX hY => simp only [map_add, hX, hY, mul_add, add_mul]

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
    [Module.Finite ℚ A] in
private theorem gradeMatrix_eq : Hₘ = (2⁻¹ : ℂ) • (J - 1) := by
  funext τ
  ext i j
  by_cases hij : i = j
  · subst j
    change (Matrix.diagonal (harrisNormOneGradingDiagonal D C τ)) i i =
      (2⁻¹ : ℂ) * (J τ i i - (1 : Matrix (Fin n) (Fin n) ℂ) i i)
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    simp only [harrisSignature, signatureMatrix, Matrix.diagonal_apply_eq,
      harrisNormOneGradingDiagonal]
    split_ifs <;> norm_num
  · change (Matrix.diagonal (harrisNormOneGradingDiagonal D C τ)) i j =
      (2⁻¹ : ℂ) * (J τ i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j)
    simp [harrisSignature, signatureMatrix, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
    [Module.Finite ℚ A] in
private theorem gradeMatrix_commute_iff (X : M) : Hₘ * X = X * Hₘ ↔ J * X = X * J := by
  rw [gradeMatrix_eq D C, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one,
    (smul_right_injective M (by norm_num : (2⁻¹ : ℂ) ≠ 0)).eq_iff, sub_left_inj]

private theorem compact_pointMatrices_commutes (hr : rankAlternative) (k : (S).maximalCompact) :
    J * pointMatrices D C k.val.val = pointMatrices D C k.val.val * J := by
  let U := pointMatrices D C k.val.val
  have hν : multiplier σ k.val.val = 1 := by
    have h := k.val.prop
    change k.val.val ∈ (similitudeReal σ (D.realPositiveKottwitzHom C)).zeroGroup at h
    rw [zeroGroup_eq_normOne σ (D.realPositiveKottwitzHom C),
      normOne_eq_multiplier_ker_of_rank D C hr] at h
    exact h
  have hunit := pointMatrices_similitude D C k.val.val
  rw [hν, Units.val_one, map_one] at hunit
  have hunit' : U * (J * star U * J) = 1 := hunit
  have hcompact := (S).mem_maximalCompact_iff_dagger_mul_self k.val |>.mp k.prop
  have hstar : star U * U = 1 := by
    have h := congrArg (harrisAmbientMatrices D C) hcompact
    rw [map_mul, map_one] at h
    change mat ((S°).dagger ((S).toUnits k.val : B)) * mat ((S).toUnits k.val : B) = 1 at h
    rw [harrisIdentityComponent_dagger_matrices] at h
    exact h
  have hJ : J * J = 1 := funext harrisSignature_sq
  have hJs : star J = J := funext star_harrisSignature
  have hj : J * star U * J = star U := by
    calc
      _ = (star U * U) * (J * star U * J) := by rw [hstar, one_mul]
      _ = _ := by rw [mul_assoc, hunit', mul_one]
  have hcomm : J * star U = star U * J := by
    calc
      _ = (J * star U * J) * J := by rw [mul_assoc (J * star U) J J, hJ, mul_one]
      _ = _ := by rw [hj]
  simpa only [star_mul, hJs, star_star] using (congrArg star hcomm).symm

private def normOneComplexCartan : (S).complexLieAlgebra →ₗ[ℂ] (S).complexLieAlgebra :=
  (S).lieCartan.baseChange ℂ

private theorem normOneComplexCartan_matrices (hr : rankAlternative) (X : (S).complexLieAlgebra) :
    normOneMatrixEquiv D C hr (normOneComplexCartan D C X) =
      J * normOneMatrixEquiv D C hr X * J := by
  have hJ : J * J = 1 := funext harrisSignature_sq
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [normOneComplexCartan, LinearMap.baseChange_tmul, normOneMatrixEquiv_tmul,
      normOneMatrixEquiv_tmul, mul_smul_comm, smul_mul_assoc]
    let X₀ := mat (X : B)
    have hreal : (X : B) ∈ (S°).lieAlgebra := (normOneLieAlgebra_eq D C hr) ▸ X.prop
    have hσ : J * star X₀ * J = -X₀ := ((mem_harrisLie_matrices_iff D C).mp hreal).2
    rw [RealReductiveGroup.coe_lieCartan, map_neg]
    change z • -mat ((S°).dagger X.val) = z • (J * X₀ * J)
    rw [harrisIdentityComponent_dagger_matrices]
    congr 1
    calc
      -star X₀ = -(J * (J * star X₀ * J) * J) := by
        rw [← mul_assoc J (J * star X₀) J, ← mul_assoc J J (star X₀), hJ, one_mul,
          mul_assoc (star X₀) J J, hJ, mul_one]
      _ = J * X₀ * J := by rw [hσ, mul_neg, neg_mul, neg_neg]
  | add X Y hX hY => simp only [map_add, hX, hY, mul_add, add_mul]

private theorem normOne_mem_kAlgebra_iff (X : (S).complexLieAlgebra) :
    X ∈ (S).kAlgebra ↔ normOneComplexCartan D C X = X := by
  let θ := normOneComplexCartan D C
  constructor
  · intro hX
    rw [← LieSubalgebra.mem_toSubmodule, (S).kAlgebra_toSubmodule_eq_span] at hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Y, hY, rfl⟩ := hx
      rw [TensorProduct.mk_apply, normOneComplexCartan, LinearMap.baseChange_tmul,
        (S).mem_realKAlgebra_iff_lieCartan.mp hY]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  · intro hX
    have hp (Y : (S).complexLieAlgebra) : (2⁻¹ : ℂ) • (Y + θ Y) ∈ (S).kAlgebra := by
      induction Y using TensorProduct.inductionOn with
      | tmul z Y =>
        have hY : Y + (S).lieCartan Y ∈ (S).realKAlgebra := by
          rw [RealReductiveGroup.mem_realKAlgebra]
          change (S).dagger ((Y : B) + -(S).dagger (Y : B)) = -((Y : B) + -(S).dagger (Y : B))
          rw [AlgebraInvolution.apply_add]
          rw [show (S).dagger (-(S).dagger (Y : B)) = -(S).dagger ((S).dagger (Y : B))
            from (S).dagger.linear.map_neg _]
          rw [AlgebraInvolution.apply_apply]
          abel
        change (2⁻¹ : ℂ) • (z ⊗ₜ[ℝ] Y + (normOneComplexCartan D C) (z ⊗ₜ[ℝ] Y)) ∈ _
        rw [normOneComplexCartan, LinearMap.baseChange_tmul, ← TensorProduct.tmul_add]
        exact (S).kAlgebra.smul_mem _ (Submodule.tmul_mem_baseChange_of_mem _ hY)
      | add Y Z hY hZ =>
        rw [map_add, show Y + Z + (θ Y + θ Z) = (Y + θ Y) + (Z + θ Z) by abel, smul_add]
        exact (S).kAlgebra.add_mem hY hZ
    have h := hp X
    change θ X = X at hX
    rw [hX, ← two_smul ℂ X, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
      one_smul] at h
    exact h

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
    [Module.Finite ℚ A] in
private theorem gradeMatrix_bracket_apply (Y : M) (τ : I) (i j : Fin n) :
    (⁅Hₘ, Y⁆ : M) τ i j =
      (harrisNormOneGradingDiagonal D C τ i - harrisNormOneGradingDiagonal D C τ j) * Y τ i j := by
  change (Matrix.diagonal (harrisNormOneGradingDiagonal D C τ) * Y τ) i j -
    (Y τ * Matrix.diagonal (harrisNormOneGradingDiagonal D C τ)) i j = _
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
    [Module.Finite ℚ A] in
private theorem gradeMatrix_entry_diff (τ : I) (i j : Fin n) :
    let c := harrisNormOneGradingDiagonal D C τ i - harrisNormOneGradingDiagonal D C τ j
    c = -1 ∨ c = 0 ∨ c = 1 := by
  dsimp only [harrisNormOneGradingDiagonal]
  split_ifs <;> norm_num

omit [Module.Finite ℚ A] in
/-- The Harris norm-one pair has its Hermitian grading and its
adjoint action in signature matrix coordinates. -/
theorem harrisNormOneHermitianGrading : HarrisNormOneHermitianGradingStatement.{u,v,w} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hr
  let e := normOneMatrixEquiv D C hr
  let H : (S).complexLieAlgebra := e.symm Hₘ
  have hH : e H = Hₘ := e.apply_symm_apply Hₘ
  have hcompactLie (X : (S).complexLieAlgebra) : X ∈ (S).kAlgebra ↔ J * e X = e X * J := by
    rw [normOne_mem_kAlgebra_iff D C]
    have hfix : normOneComplexCartan D C X = X ↔ J * e X * J = e X := by
      rw [← normOneComplexCartan_matrices D C hr]
      exact e.injective.eq_iff.symm
    rw [hfix]
    have hJ : J * J = 1 := funext harrisSignature_sq
    constructor
    · intro h
      simpa only [mul_assoc, hJ, mul_one] using congrArg (fun t : M => t * J) h
    · intro h
      rw [h, mul_assoc, hJ, mul_one]
  let grading : HermitianGrading (S).harishChandraPair := {
    element := H
    ad_element := by
      intro k
      apply e.injective
      change e ((S).complexAdjoint k.val H) = e H
      rw [normOneMatrixEquiv_adjoint D C hr, hH]
      have h := (gradeMatrix_commute_iff D C (pointMatrices D C k.val.val)).mpr
        (compact_pointMatrices_commutes D C hr k)
      rw [← h, mul_assoc, ← pointMatrices_mul D C]
      change Hₘ * pointMatrices D C (k.val.val * (k.val.val)⁻¹) = Hₘ
      rw [mul_inv_cancel, show pointMatrices D C 1 = 1 from (D.realMatrixEquiv C).map_one, mul_one]
    eigenspace_sup := by
      apply top_unique
      intro X _
      let diff (τ : I) (i j : Fin n) :=
        harrisNormOneGradingDiagonal D C τ i - harrisNormOneGradingDiagonal D C τ j
      let piece (c : ℂ) : M := fun τ i j => if diff τ i j = c then e X τ i j else 0
      let y (c : ℂ) := e.symm (piece c)
      have hpiece (c : ℂ) : e (y c) = piece c := e.apply_symm_apply _
      have hy (c : ℂ) : y c ∈ Module.End.eigenspace (LieAlgebra.ad ℂ _ H) c := by
        rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply]
        refine e.injective (show e ⁅H, y c⁆ = e (c • y c) from ?_)
        have hsmul : e (c • y c) = c • e (y c) := e.map_smul c (y c)
        rw [e.map_lie, hsmul, hH, hpiece]
        funext τ
        ext i j
        rw [gradeMatrix_bracket_apply D C]
        change diff τ i j * piece c τ i j = c * piece c τ i j
        by_cases h : diff τ i j = c
        · rw [h]
        · simp [piece, h]
      have hySum : y (-1) + y 0 + y 1 = X := by
        refine e.injective (show e (y (-1) + y 0 + y 1) = e X from ?_)
        simp only [map_add, hpiece]
        funext τ
        ext i j
        change piece (-1) τ i j + piece 0 τ i j + piece 1 τ i j = e X τ i j
        have h : diff τ i j = -1 ∨ diff τ i j = 0 ∨ diff τ i j = 1 :=
          gradeMatrix_entry_diff D C τ i j
        rcases h with h | h | h <;> simp [piece, h] <;> norm_num
      exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup.mpr ⟨_, hy (-1), _, hy 0, rfl⟩,
        _, hy 1, hySum⟩
    mem_kAlgebra_iff := by
      intro X
      change X ∈ (S).kAlgebra ↔ ⁅H, X⁆ = 0
      have hbracket : ⁅H, X⁆ = 0 ↔ Hₘ * e X = e X * Hₘ := by
        calc
          ⁅H, X⁆ = 0 ↔ e ⁅H, X⁆ = e 0 := e.injective.eq_iff.symm
          _ ↔ _ := by rw [e.map_lie, map_zero, hH]; exact sub_eq_zero
      rw [hcompactLie, hbracket, gradeMatrix_commute_iff D C] }
  refine ⟨e, grading, hH, normOneMatrixEquiv_tmul D C hr,
    normOneMatrixEquiv_adjoint D C hr, ?_, ?_⟩
  · intro X
    rw [hcompactLie]
    constructor
    · intro h
      simpa [harrisSignature] using (congrFun h C.distinguished).symm
    · intro h
      funext τ
      by_cases hτ : τ = C.distinguished
      · subst τ
        simpa [harrisSignature] using h.symm
      · simp [harrisSignature, hτ, signatureMatrix_self]
  · intro X
    have hX : (X : B) ∈ (S°).lieAlgebra := (normOneLieAlgebra_eq D C hr) ▸ X.prop
    exact ((mem_harrisLie_matrices_iff D C).mp hX).1

end Langlands.RealReductive.Bridge
