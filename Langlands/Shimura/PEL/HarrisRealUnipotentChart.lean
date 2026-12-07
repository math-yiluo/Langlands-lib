import Langlands.Shimura.PEL.HarrisRealParabolicKernel

/-! # Exponential coordinates on the real unipotent radical -/

noncomputable section

open NumberField Matrix Topology
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "B" => ℝ ⊗[ℚ] A
local notation "Places" => E →+* ℝ
local notation "place" => C.distinguished
local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "H" => HarrisRealGroup (r + 2) Places place
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "π" => harrisRealParabolicProjection D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "𝔫" => harrisRealWittPositive D C
local notation "e" => D.realMatrixEquiv C
local notation "W" => harrisRealWittEvaluation D C
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis

private local instance : Fintype Places := Fintype.ofFinite Places
private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B

private theorem wittProduct_mem_positive {U V : Mat}
    (hU : U ∈ positive a b) (hV : V ∈ positive a b) : U * V ∈ positive a b := by
  apply mem_positive.mpr
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : weight a b i ≤ weight a b k
  · rw [mem_positive.mp hU i k hk, zero_mul]
  · rw [mem_positive.mp hV k j (by omega), mul_zero]

private theorem wittTriple_eq_zero {U V T : Mat}
    (hU : U ∈ positive a b) (hV : V ∈ positive a b) (hT : T ∈ positive a b) :
    U * V * T = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hil : weight a b i ≤ weight a b l
  · rw [mem_positive.mp hU i l hil, zero_mul, zero_mul]
  by_cases hlk : weight a b l ≤ weight a b k
  · rw [mem_positive.mp hV l k hlk, mul_zero, zero_mul]
  have hlo := neg_one_le_weight a b j
  have hhi := weight_le_one a b i
  rw [mem_positive.mp hT k j (by omega), mul_zero]

/-- Every triple product of positive real Witt Lie directions vanishes in
the real tensor algebra. -/
theorem harrisRealWittPositive_triple_eq_zero (X Y Z : 𝔫) :
    (X.val : B) * (Y.val : B) * (Z.val : B) = 0 := by
  obtain ⟨hx, hxo⟩ := (mem_harrisRealWittPositive_iff D C X.val).mp X.property
  obtain ⟨hy, _⟩ := (mem_harrisRealWittPositive_iff D C Y.val).mp Y.property
  obtain ⟨hz, _⟩ := (mem_harrisRealWittPositive_iff D C Z.val).mp Z.property
  apply (e).injective
  funext i
  by_cases hi : i = place
  · subst i
    apply (wittConjugation hab).symm.injective
    change W ((X.val : B) * (Y.val : B) * (Z.val : B)) = W 0
    rw [map_mul, map_mul, map_zero]
    exact wittTriple_eq_zero hx hy hz
  · rw [map_mul, map_mul, map_zero, Pi.mul_apply, Pi.mul_apply, hxo i hi,
      zero_mul, zero_mul, Pi.zero_apply]

private theorem positive_pow_three (Y : 𝔫) : (Y.val : B) ^ 3 = 0 := by
  rw [pow_succ, pow_two]
  exact harrisRealWittPositive_triple_eq_zero D C Y Y Y

private theorem realExp_of_cube_zero (X : B) (hX : X ^ 3 = 0) :
    D.realExp C X = 1 + X + (1 / 2 : ℝ) • X ^ 2 := by
  apply (e).injective
  rw [D.realMatrixEquiv_realExp C, map_add, map_add, map_one, map_smul, map_pow,
    NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hU : (e X) ^ 3 = 0 := by rw [← map_pow, hX, map_zero]
  change (∑' j : ℕ, (↑j.factorial : ℝ)⁻¹ • (e X) ^ j) = _
  rw [tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  · intro j hj
    rw [pow_eq_zero_of_le (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))) hU,
      smul_zero]

/-- The exponential on the positive Lie algebra is a quadratic polynomial. -/
theorem harrisRealExp_wittPositive (Y : 𝔫) :
    D.realExp C (Y.val : B) = 1 + (Y.val : B) + (1 / 2 : ℝ) • (Y.val : B) ^ 2 :=
  realExp_of_cube_zero D C _ (positive_pow_three D C Y)

private theorem wittBasis_line :
    wittBasis hab (Pi.single a (1 : ℂ)) = harrisIsotropicColumn hr := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [wittBasis, Ne.symm hab]
  · have hb : (j.castSucc : Fin (r + 2)) ≠ b := Fin.castSucc_ne_last j
    by_cases hj : j = 0
    · subst j
      simp [wittBasis, harrisIsotropicColumn]
    · have ha : (j.castSucc : Fin (r + 2)) ≠ a :=
        fun h => hj (Fin.ext (congrArg (fun i : Fin (r + 2) => i.val) h))
      simp [wittBasis, harrisIsotropicColumn, ha, hb, hj]

private theorem wittConjugation_mulVec (T : Mat) (v : Fin (r + 2) → ℂ) :
    wittConjugation hab T *ᵥ wittBasis hab v = wittBasis hab (T *ᵥ v) := by
  change Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
    ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' T))) (wittBasis hab v) = _
  simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]

private def positivePoint (Y : 𝔫) : N := by
  let g := D.pointsExp C Y.val
  let U := W (D.realExp C (Y.val : B)) - 1
  have hU : U ∈ positive a b := by
    obtain ⟨hy, _⟩ := (mem_harrisRealWittPositive_iff D C Y.val).mp Y.property
    dsimp only [U]
    rw [harrisRealExp_wittPositive, map_add, map_add, map_one, map_smul, map_pow,
      add_assoc, add_sub_cancel_left, pow_two]
    exact (positive a b).add_mem hy
      ((positive a b).smul_mem (algebraMap ℝ ℂ (1 / 2)) (wittProduct_mem_positive hy hy))
  have hW : W (D.realExp C (Y.val : B)) = 1 + U := by dsimp [U]; abel
  have hcol : (1 + U) *ᵥ Pi.single a 1 = Pi.single a 1 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_left, Matrix.mulVec_single_one]
    ext i
    rw [Matrix.col_apply, Pi.zero_apply, mem_positive.mp hU i a
      (by rw [weight_left]; exact weight_le_one a b i)]
  have hg : g ∈ P := by
    change chart g ∈ harrisIsotropicLineStabilizer hr
    apply (mem_harrisIsotropicLineStabilizer_iff hr _).mpr
    refine ⟨1, ?_⟩
    have he : (harrisMatrixAt place (chart g) : Mat) = wittConjugation hab (1 + U) := by
      apply (wittConjugation hab).symm.injective
      change W (D.realExp C (Y.val : B)) = (wittConjugation hab).symm (wittConjugation hab (1 + U))
      rw [hW, AlgEquiv.symm_apply_apply]
    rw [he, Units.val_one, one_smul, ← wittBasis_line, wittConjugation_mulVec, hcol]
  let p : P := ⟨g, hg⟩
  let p' : harrisIsotropicLineStabilizer (I := Places) (d := place) hr := ⟨chart g, hg⟩
  have hmat : harrisWittParabolicMatrix p' = 1 + U := hW
  have hline : (harrisIsotropicLineCharacter hr p' : ℂ) = 1 := by
    rw [← harrisWittParabolicMatrix_firstDiagonal, hmat, Matrix.add_apply, Matrix.one_apply_eq,
      mem_positive.mp hU a a le_rfl, add_zero]
  have hν' := harrisWittParabolicMatrix_lastDiagonal p'
  rw [hline, star_one, one_mul, hmat, Matrix.add_apply, Matrix.one_apply_eq,
    mem_positive.mp hU b b le_rfl, add_zero] at hν'
  have hν : g.val.2 = 1 := by
    change (D.rationalInvolution.baseChange ℝ).multiplier g = 1
    rw [← C.realSimilitudesEquiv_multiplier D.totallyRealBasis g]
    apply Units.ext
    apply Complex.ofReal_injective
    change ((chart g).val.2.val : ℂ) = Complex.ofReal (↑(1 : ℝˣ))
    rw [Units.val_one, Complex.ofReal_one]
    exact hν'.symm
  refine ⟨p, ?_⟩
  change π p = 1
  refine Prod.ext (Units.ext hline) (Prod.ext hν (Prod.ext ?_ ?_))
  · apply Units.ext
    change (harrisParabolicMiddleBlock p' : Matrix (Middle a b) (Middle a b) ℂ) = 1
    rw [harrisParabolicMiddleBlock_val, hmat]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.add_apply, mem_positive.mp hU i j, add_zero]
    · simp [Matrix.one_apply, Subtype.ext_iff]
    · simp [weight, i.property.1, i.property.2, j.property.1, j.property.2]
  · funext i
    apply Units.ext
    change (e (D.realExp C (Y.val : B))) i.val = 1
    have hy := ((mem_harrisRealWittPositive_iff D C Y.val).mp Y.property).2 i.val i.property
    rw [harrisRealExp_wittPositive, map_add, map_add, map_one, map_smul, map_pow,
      Pi.add_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, Pi.pow_apply, hy]
    simp

private def logPolynomial (U : B) : B :=
  (U - 1) - (1 / 2 : ℝ) • (U - 1) ^ 2

private theorem logPolynomial_exp (Y : 𝔫) :
    logPolynomial (D.realExp C (Y.val : B)) = (Y.val : B) := by
  let X := (Y.val : B)
  let T := (1 / 2 : ℝ) • X ^ 2
  have hX : X ^ 3 = 0 := positive_pow_three D C Y
  have hXT : X * T = 0 := by
    rw [show T = (1 / 2 : ℝ) • X ^ 2 from rfl, mul_smul_comm, ← pow_succ', hX, smul_zero]
  have hTX : T * X = 0 := by
    rw [show T = (1 / 2 : ℝ) • X ^ 2 from rfl, smul_mul_assoc, ← pow_succ, hX, smul_zero]
  have hTT : T * T = 0 := by
    rw [show T = (1 / 2 : ℝ) • X ^ 2 from rfl, smul_mul_assoc, mul_smul_comm, ← pow_add,
      pow_eq_zero_of_le (by decide : 3 ≤ 2 + 2) hX, smul_zero, smul_zero]
  have hsq : (X + T) ^ 2 = X ^ 2 := by
    rw [pow_two, add_mul, mul_add, mul_add, hXT, hTX, hTT, add_zero, add_zero, add_zero, pow_two]
  rw [logPolynomial, harrisRealExp_wittPositive]
  change (1 + X + T - 1) - (1 / 2 : ℝ) • (1 + X + T - 1) ^ 2 = X
  rw [add_assoc, add_sub_cancel_left, hsq]
  exact add_sub_cancel_right X T

/-- Exponential and the quadratic logarithm give inverse coordinates on the
real parabolic projection kernel. -/
def harrisRealUnipotentExp : 𝔫 ≃ₜ N := by
  let f := positivePoint D C
  have hlog (Y : 𝔫) : logPolynomial ((((f Y).val : P) : G).val.1 : B) = (Y.val : B) :=
    logPolynomial_exp D C Y
  have hf : Function.Bijective f := by
    constructor
    · intro X Y h
      apply Subtype.ext
      apply Subtype.ext
      rw [← hlog X, ← hlog Y, h]
    · intro u
      obtain ⟨Y, he, hw, ho⟩ := harrisRealParabolicKernelLogStatement D C u.val u.property
      refine ⟨⟨Y, (mem_harrisRealWittPositive_iff D C Y).mpr ⟨hw, ho⟩⟩, ?_⟩
      exact Subtype.ext (Subtype.ext he)
  let F := Equiv.ofBijective f hf
  refine { toEquiv := F, continuous_toFun := ?_, continuous_invFun := ?_ }
  · let e₀ := D.realMatrixEquiv C
    have he : Continuous e₀ := IsModuleTopology.continuous_of_linearMap e₀.toLinearMap
    have he' : Continuous e₀.symm := e₀.symm.toLinearMap.continuous_of_finiteDimensional
    have hExp : Continuous (NormedSpace.exp : (Places → Mat) → Places → Mat) :=
      continuous_iff_continuousAt.mpr fun U => (NormedSpace.exp_analytic (𝕂 := ℝ) U).continuousAt
    have hexp : Continuous (D.realExp C) := he'.comp (hExp.comp he)
    have hval : Continuous fun Y : 𝔫 => (Y.val : B) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hunit : Continuous fun Y : 𝔫 => (D.pointsExp C Y.val).val.1 :=
      Units.continuous_iff.mpr ⟨hexp.comp hval, hexp.comp hval.neg⟩
    have hν (Y : 𝔫) : (D.pointsExp C Y.val).val.2 = 1 := by
      have h : π (f Y).val = 1 := (f Y).property
      exact congrArg (fun v => v.2.1) h
    have hcν : Continuous fun Y : 𝔫 => (D.pointsExp C Y.val).val.2 := by
      simp only [hν, continuous_const]
    exact (((hunit.prodMk hcν).subtype_mk _).subtype_mk _).subtype_mk _
  · let : Module.Finite ℚ A := D.finite_rat
    let : ContinuousMul B := ⟨IsModuleTopology.continuous_mul_of_finite ℝ B⟩
    have hunit : Continuous fun g : G => g.val.1 :=
      continuous_fst.comp continuous_subtype_val
    have hval : Continuous fun u : N => (((u.val : P) : G).val.1 : B) :=
      Units.continuous_val.comp
        ((hunit.comp continuous_subtype_val).comp continuous_subtype_val)
    have hX : Continuous fun u : N => (((u.val : P) : G).val.1 : B) - 1 :=
      hval.sub continuous_const
    have hc : Continuous fun u : N => logPolynomial (((u.val : P) : G).val.1 : B) :=
      hX.sub ((hX.pow 2).const_smul (1 / 2 : ℝ))
    have hpoly (u : N) : ((F.symm u).val : B) = logPolynomial (((u.val : P) : G).val.1 : B) := by
      have h : f (F.symm u) = u := F.apply_symm_apply u
      simpa only [h] using (hlog (F.symm u)).symm
    have hinv := hc.congr (fun u => (hpoly u).symm)
    exact (hinv.subtype_mk _).subtype_mk _

@[simp] theorem harrisRealUnipotentExp_apply_val (Y : 𝔫) :
    (((harrisRealUnipotentExp D C Y).val : P) : G) = D.pointsExp C Y.val := rfl

/-- The logarithm in exponential coordinates is computed from the underlying unit. -/
theorem harrisRealUnipotentExp_symm_val (u : N) :
    ((harrisRealUnipotentExp D C).symm u |>.val : B) =
      let T := (((u.val : P) : G).val.1 : B) - 1
      T - (1 / 2 : ℝ) • T ^ 2 := by
  let Y := (harrisRealUnipotentExp D C).symm u
  have h := (harrisRealUnipotentExp D C).apply_symm_apply u
  have he : D.pointsExp C Y.val = ((u.val : P) : G) :=
    congrArg (fun n : N => ((n.val : P) : G)) h
  change (Y.val : B) = logPolynomial (((u.val : P) : G).val.1 : B)
  rw [← he]
  exact (logPolynomial_exp D C Y).symm

end Langlands.Shimura.KottwitzReal
