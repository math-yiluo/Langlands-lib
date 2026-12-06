import Langlands.Shimura.Coefficients.AlgebraicUnipotentStability
import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.HarrisComplexLieSplitting
import Langlands.Shimura.Unitary.RationalScalarExtension
import Langlands.Shimura.Unitary.SimilitudeLieChart
import Langlands.Covering.KazhdanPatterson.WeylMatrices
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement
import Mathlib.Algebra.Group.Submonoid.Finite

/-! # Lie stability for Harris coefficient representations -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open NumberField Algebra AlgebraInvolution Matrix
open scoped Classical TensorProduct

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "G" => D.rationalInvolution
local notation "B" => ℂ ⊗[ℚ] A
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "e" => C.scalarMatrixEquiv D.totallyRealBasis ℂ

private theorem scalarMatrixEquiv_realToComplex (X : ℝ ⊗[ℚ] A) (i : I) :
    e (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) X) i =
      (D.realMatrixEquiv C X i, (D.realMatrixEquiv C X i).map star) := by
  have ht : baseChangeTowerEquiv ℚ ℝ ℂ A
      (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) X) = (1 : ℂ) ⊗ₜ[ℝ] X := by
    apply (baseChangeTowerEquiv ℚ ℝ ℂ A).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    induction X using TensorProduct.inductionOn with
    | tmul r a =>
      rw [changeCoefficients_tmul, baseChangeTowerEquiv_symm_tmul]
      change (r : ℂ) ⊗ₜ[ℚ] a = (r • (1 : ℂ)) ⊗ₜ[ℚ] a
      rw [Algebra.smul_def, mul_one]
      rfl
    | add X Y hX hY => simp only [map_add, TensorProduct.tmul_add, hX, hY]
  rw [HarrisSignatureCharts.scalarMatrixEquiv, AlgEquiv.trans_apply, ht,
    HarrisSignatureCharts.iteratedScalarMatrixEquiv_tmul, one_smul, one_smul]
  rfl

private theorem scalarMatrixEquiv_complexLieLinear_fst (x : D.complexLieAlgebra) (i : I) :
    (e (D.complexLieLinear x) i).1 = (D.complexLieChartEquiv C x).matrices i := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [D.complexLieLinear_tmul, map_smul, D.complexLieChartEquiv_tmul]
    change z • (e (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) (X : ℝ ⊗[ℚ] A)) i).1 =
      z • D.realMatrixEquiv C X i
    rw [scalarMatrixEquiv_realToComplex D C]
  | add X Y hX hY =>
    rw [map_add, map_add, map_add]
    change (e (D.complexLieLinear X) i).1 + (e (D.complexLieLinear Y) i).1 =
      (D.complexLieChartEquiv C X).matrices i + (D.complexLieChartEquiv C Y).matrices i
    rw [hX, hY]

private theorem complexLieLinear_add_involution (x : D.complexLieAlgebra) :
    D.complexLieLinear x + (G).baseChange ℂ (D.complexLieLinear x) =
      algebraMap ℂ B (D.complexLieChartEquiv C x).factor := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [D.complexLieLinear_tmul, ((G).baseChange ℂ).apply_smul, ← smul_add,
      D.complexLieChartEquiv_tmul]
    let c := ((G).baseChange ℝ).lieMultiplier D.injective_algebraMap_real X
    have hX := ((G).baseChange ℝ).add_apply_eq_lieMultiplier D.injective_algebraMap_real X
    change z • (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) (X : ℝ ⊗[ℚ] A) +
      (G).baseChange ℂ (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) (X : ℝ ⊗[ℚ] A))) =
      algebraMap ℂ B (z * (c : ℂ))
    rw [← changeCoefficients_involution, ← map_add, hX, changeCoefficients_scalar, Algebra.smul_def,
      _root_.map_mul]
    rfl
  | add X Y hX hY =>
    rw [map_add, ((G).baseChange ℂ).apply_add, map_add]
    change D.complexLieLinear X + D.complexLieLinear Y +
      ((G).baseChange ℂ (D.complexLieLinear X) + (G).baseChange ℂ (D.complexLieLinear Y)) =
      algebraMap ℂ B ((D.complexLieChartEquiv C X).factor + (D.complexLieChartEquiv C Y).factor)
    rw [map_add, ← hX, ← hY]
    abel

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "Q" => ℂ ⊗[L] (L ⊗[ℚ] A)
local notation "ξ" => ℂ ⊗[L] W
local notation "U" => (I → Mˣ) × ℂˣ
local notation "Gℂ" => ((G).baseChange L).Points ℂ

/-- The complex points of the coefficient group split into one general linear factor at each
real place and the common similitude multiplier. -/
def complexCoefficientPointSplitting : Gℂ ≃* U :=
  (baseChangeTowerSimilitudes L ℂ (G)).symm.trans (C.scalarGroupSplitting D.totallyRealBasis ℂ)

private theorem complexCoefficientPointSplitting_tower (g : (G).Points ℂ) :
    complexCoefficientPointSplitting D C ((G).towerPoints L ℂ g) =
      C.scalarGroupSplitting D.totallyRealBasis ℂ g := by
  rw [← (G).baseChangeTowerSimilitudes_toMonoidHom_eq_towerPoints L ℂ]
  exact congrArg (C.scalarGroupSplitting D.totallyRealBasis ℂ)
    ((baseChangeTowerSimilitudes L ℂ (G)).symm_apply_apply g)

private theorem stable_splitTransvection (V : Submodule ℂ ξ)
    (hV : ∀ X, ∀ v ∈ V, D.coefficientLie ρ X v ∈ V)
    (i : I) (p q : Fin n) (hpq : p ≠ q) (t : ℂ) (v : ξ) (hv : v ∈ V) :
    ρ.act ℂ ((complexCoefficientPointSplitting D C).symm
      (Pi.mulSingle i (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hpq t)), 1)) v ∈ V := by
  let Z : I → M := Pi.single i (Matrix.single p q 1)
  let x := (D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 Z)
  let Y := D.complexLieLinear x
  have hx : D.complexLieChartEquiv C x = HarrisLieAlgebra.mk 0 Z :=
    (D.complexLieChartEquiv C).apply_symm_apply _
  have hfst (j : I) : (e Y j).1 = Z j := by
    rw [scalarMatrixEquiv_complexLieLinear_fst D C, hx, HarrisLieAlgebra.matrices_mk]
  have hskew : ((G).baseChange ℂ) Y = -Y := by
    have hsum : Y + ((G).baseChange ℂ) Y = 0 := by
      rw [complexLieLinear_add_involution D C, hx, HarrisLieAlgebra.factor_mk, map_zero]
    exact eq_neg_of_add_eq_zero_right hsum
  have hZ (j : I) : Z j * Z j = 0 := by
    by_cases hj : j = i
    · subst j
      simp [Z, Matrix.single_mul_single_of_ne (c := (1 : ℂ)) p q p hpq.symm (1 : ℂ)]
    · simp [Z, Pi.single_eq_of_ne hj]
  have hYY : Y * Y = 0 := by
    apply (e).injective
    rw [_root_.map_mul, map_zero]
    funext j
    have h₂ : (e Y j).2 =
        -ComplexMatrix.signatureTransposeOver ℂ n (if j = C.distinguished then n - 1 else n) (Z j) := by
      have h := congrArg (fun z : B => (e z j).2) hskew
      rw [C.scalarMatrixEquiv_involution ℂ D.totallyRealBasis, map_neg] at h
      change (ComplexMatrix.scalarSignatureInvolution ℂ n
        (if j = C.distinguished then n - 1 else n) (e Y j)).2 = -(e Y j).2 at h
      rw [ComplexMatrix.scalarSignatureInvolution_apply, hfst] at h
      simpa only [neg_neg] using (congrArg Neg.neg h).symm
    apply Prod.ext
    · change (e Y j).1 * (e Y j).1 = 0
      rw [hfst, hZ]
    · change (e Y j).2 * (e Y j).2 = 0
      rw [h₂, neg_mul_neg]
      let θ := ComplexMatrix.signatureTransposeInvolution ℂ n (if j = C.distinguished then n - 1 else n)
      change θ (Z j) * θ (Z j) = 0
      rw [← θ.apply_mul, hZ, θ.apply_zero]
  let f := towerMap (A := A) L ℂ
  let X := f Y
  have hX : (((G).baseChange L).baseChange ℂ) X = -X := by
    change ((G).baseChange L).baseChange ℂ (towerMap L ℂ Y) = -towerMap L ℂ Y
    rw [← towerMap_involution G, hskew, map_neg]
  have hXX : X * X = 0 := by
    rw [← _root_.map_mul f, hYY, map_zero]
  have hsum : X + (((G).baseChange L).baseChange ℂ) X = algebraMap ℂ Q 0 := by
    rw [hX, add_neg_cancel, map_zero]
  have hdiff : D.coefficientLie ρ x = ρ.tangentDifferential X 0 hsum := by
    rw [D.coefficientLie_apply, ρ.differential_apply]
    apply ρ.tangentDifferential_congr
    · rfl
    · exact (((G).baseChange L).baseChange ℂ).lieMultiplier_eq (D.injective_algebraMap_complex L) _ hsum
  have hpoint : complexCoefficientPointSplitting D C (((G).baseChange L).squareZeroUnipotentPoint X hX hXX t) =
      (Pi.mulSingle i (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hpq t)), 1) := by
    let g := (G).squareZeroUnipotentPoint Y hskew hYY t
    have hg : (G).towerPoints L ℂ g = ((G).baseChange L).squareZeroUnipotentPoint X hX hXX t := by
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        change f (1 + t • Y) = 1 + t • X
        rw [map_add, _root_.map_one, map_smul]
      · rfl
    rw [← hg, complexCoefficientPointSplitting_tower D C]
    apply Prod.ext
    · funext j
      apply Units.ext
      change (e (1 + t • Y) j).1 =
        ((Pi.mulSingle i (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hpq t)) : I → Mˣ) j : M)
      rw [map_add, _root_.map_one, map_smul]
      change 1 + t • (e Y j).1 = _
      rw [hfst]
      by_cases hj : j = i
      · subst j
        simp only [Z, Pi.single_eq_same, Pi.mulSingle_eq_same,
          SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.transvection_coe]
        congr 1
        ext r s
        by_cases hr : p = r <;> by_cases hs : q = s <;>
          simp [hr, hs]
      · simp [Z, Pi.single_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj]
    · rfl
  have hs := stable_squareZeroUnipotentPoint_of_tangent ρ X hX hXX hsum V
    (fun z hz => hdiff ▸ hV x z hz) t v hv
  rwa [← hpoint, MulEquiv.symm_apply_apply]

variable [FiniteDimensional L W]

include C

set_option maxHeartbeats 800000 in
/-- A subspace stable under the Harris coefficient differential is stable under every complex
point when the algebraic coefficient representation is irreducible. -/
theorem stable_coefficientPoint_of_stable_coefficientLie (hirr : IsIrreducibleCoefficient D ρ)
    (V : Submodule ℂ ξ) (hV : ∀ X, ∀ v ∈ V, D.coefficientLie ρ X v ∈ V)
    (g : Gℂ) (v : ξ) (hv : v ∈ V) : ρ.act ℂ g v ∈ V := by
  let τ : Representation ℂ Gℂ ξ :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ)
  let : τ.IsIrreducible := hirr
  let split : Gℂ ≃* U := complexCoefficientPointSplitting D C
  let P : Submonoid U :=
    { carrier := {g | ∀ w ∈ V, τ (split.symm g) w ∈ V}
      one_mem' := by
        intro w hw
        simpa only [_root_.map_one, Module.End.one_apply] using hw
      mul_mem' := by
        intro a b ha hb w hw
        change τ (split.symm (a * b)) w ∈ V
        rw [_root_.map_mul, _root_.map_mul, Module.End.mul_apply]
        exact ha _ (hb w hw) }
  have hcenter (z : U) (hz : z ∈ Subgroup.center U) : z ∈ P := by
    have hpre : split.symm z ∈ Submonoid.center Gℂ := by
      refine Submonoid.mem_center_iff.mpr fun x => split.injective ?_
      simpa only [_root_.map_mul, MulEquiv.apply_symm_apply] using Subgroup.mem_center_iff.mp hz (split x)
    obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := τ)).2 (Representation.IntertwiningMap.centralMul τ _ hpre)
    intro w hw
    have h := congrArg (fun T : τ.IntertwiningMap τ => T w) hc
    change c • w = τ (split.symm z) w at h
    change τ (split.symm z) w ∈ V
    rw [← h]
    exact V.smul_mem c hw
  have hSL (i : I) (s : SpecialLinearGroup (Fin n) ℂ) :
      (Pi.mulSingle i (SpecialLinearGroup.toGL s), 1) ∈ P := by
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr C.rank_gt_one
    let f : SpecialLinearGroup (Fin n) ℂ →* U :=
      (MonoidHom.inl (I → Mˣ) ℂˣ).comp
        ((MonoidHom.mulSingle (fun _ : I => Mˣ) i).comp SpecialLinearGroup.toGL)
    change f s ∈ P
    have hroot (p q : Fin n) (hpq : p ≠ q) (t : ℂ) :
        f (SpecialLinearGroup.transvection hpq t) ∈ P :=
      fun w hw => stable_splitTransvection D C ρ V hV i p q hpq t w hw
    have hmul (a b : SpecialLinearGroup (Fin n) ℂ) : f a ∈ P → f b ∈ P → f (a * b) ∈ P := by
      rw [_root_.map_mul]
      exact P.mul_mem
    refine SpecialLinearGroup.diagonal_transvection_induction' (fun s => f s ∈ P) s ?_ hroot hmul
    intro p q hpq c hc
    let u := Units.mk0 c hc
    have hdiag : SpecialLinearGroup.diag2n hpq c hc =
        Langlands.KazhdanPatterson.rootWeylMatrix p q hpq u *
          Langlands.KazhdanPatterson.rootWeylMatrix p q hpq (-1) := by
      apply SpecialLinearGroup.toGL_injective
      rw [Langlands.KazhdanPatterson.toGL_rootWeylMatrix_mul_negOne]
      apply Units.ext
      rw [SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.diag2n_coe,
        Langlands.GeneralLinear.Iwasawa.diagonalUnits_val]
      congr 1
      funext j
      split_ifs <;> simp [u, Units.val_inv_eq_inv_val]
    have hw (a : ℂˣ) : f (Langlands.KazhdanPatterson.rootWeylMatrix p q hpq a) ∈ P :=
      hmul _ _ (hroot p q hpq _) (hmul _ _ (hroot q p hpq.symm _) (hroot p q hpq _))
    rw [hdiag]
    exact hmul _ _ (hw _) (hw _)
  have hGL (i : I) (g' : Mˣ) : (Pi.mulSingle i g', 1) ∈ P := by
    have hn : 0 < n := Nat.zero_lt_of_lt C.rank_gt_one
    obtain ⟨a, ha⟩ : ∃ a : ℂ, a ^ n = (Matrix.GeneralLinearGroup.det g' : ℂ) :=
      IsAlgClosed.exists_pow_nat_eq _ hn
    have ha0 : a ≠ 0 := by
      intro hz
      rw [hz, zero_pow hn.ne'] at ha
      exact (Matrix.GeneralLinearGroup.det g').ne_zero ha.symm
    let u := Units.mk0 a ha0
    let s := Matrix.GeneralLinearGroup.scalar (Fin n) u
    have hsdet : Matrix.GeneralLinearGroup.det s = Matrix.GeneralLinearGroup.det g' := by
      apply Units.ext
      rw [Matrix.GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val, Fintype.card_fin]
      exact ha
    have hk : s⁻¹ * g' ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) ℂ →* Mˣ).range := by
      rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, _root_.map_mul, map_inv, hsdet,
        inv_mul_cancel]
    obtain ⟨k, hk⟩ := hk
    have hs : (Pi.mulSingle i s, (1 : ℂˣ)) ∈ P := by
      apply hcenter
      refine Subgroup.mem_center_iff.mpr fun z => Prod.ext ?_ ?_
      · funext j
        change z.1 j * (Pi.mulSingle i s : I → Mˣ) j = (Pi.mulSingle i s : I → Mˣ) j * z.1 j
        by_cases hj : j = i
        · subst j
          rw [Pi.mulSingle_eq_same, Matrix.GeneralLinearGroup.scalar_commute]
        · rw [Pi.mulSingle_eq_of_ne hj, one_mul, mul_one]
      · simp
    have heq : s * SpecialLinearGroup.toGL k = g' := by
      rw [hk, ← mul_assoc, mul_inv_cancel, one_mul]
    have h := P.mul_mem hs (hSL i k)
    rwa [Prod.mk_mul_mk, mul_one, ← Pi.mulSingle_mul, heq] at h
  let P₁ := P.comap (MonoidHom.inl (I → Mˣ) ℂˣ)
  have h₁ : (split g).1 ∈ P₁ :=
    Submonoid.pi_mem_of_mulSingle_mem _ fun i => hGL i ((split g).1 i)
  have h₂ : (1, (split g).2) ∈ P := by
    apply hcenter
    exact Subgroup.mem_center_iff.mpr fun z => Prod.ext (by simp) (mul_comm _ _)
  have hs : split g ∈ P := by
    have h := P.mul_mem (show ((split g).1, (1 : ℂˣ)) ∈ P from h₁) h₂
    simpa only [Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta] using h
  have h := hs v hv
  change τ (split.symm (split g)) v ∈ V at h
  rw [MulEquiv.symm_apply_apply] at h
  exact h

/-- The complexified Harris Lie algebra acts irreducibly on an irreducible algebraic coefficient
system. -/
theorem isIrreducible_coefficientLie (hirr : IsIrreducibleCoefficient D ρ) :
    Langlands.Archimedean.IsIrreducibleLieRepresentation (D.coefficientLie ρ) := by
  let τ : Representation ℂ Gℂ ξ :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ)
  let hτ : τ.IsIrreducible := hirr
  let : τ.IsIrreducible := hτ
  refine ⟨IsSimpleModule.nontrivial (MonoidAlgebra ℂ Gℂ) τ.asModule, ?_⟩
  intro V hV
  let S : Subrepresentation τ :=
    ⟨V, fun g _ hv => stable_coefficientPoint_of_stable_coefficientLie D C ρ hirr V hV g _ hv⟩
  rcases hτ.eq_bot_or_eq_top S with h | h
  · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule h)

end Langlands.Shimura.KottwitzReal
