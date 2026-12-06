import Langlands.Shimura.PEL.HarrisPositiveExponential
import Langlands.Shimura.Unitary.HarrisWittParabolic

/-! # The matrix projection of the real isotropic-line stabilizer -/

noncomputable section

open Algebra NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "Mid" => Middle a b
local notation "mid" => fun i : Fin (r + 2) => i ≠ a ∧ i ≠ b
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r

variable (r) in
private abbrev flagAlgebra : Subalgebra ℂ Mat :=
  Matrix.blockTriangularSubalgebra ℂ ℂ (fun i : Fin (r + 2) => -weight a b i)

private theorem middle_weight (i : Mid) : weight a b (i : Fin (r + 2)) = 0 := by
  simp [weight, i.2.1, i.2.2]

private theorem flag_first_zero (V : flagAlgebra r) {i : Fin (r + 2)} (hi : i ≠ a) :
    (V : Mat) i a = 0 := by
  have h := @weight_le_zero (Fin (r + 2)) _ a b i hi
  exact V.2 (i := i) (j := a) (by change -weight a b a < -weight a b i; simp; omega)

private theorem flag_last_zero (V : flagAlgebra r) {j : Fin (r + 2)} (hj : j ≠ b) :
    (V : Mat) b j = 0 := by
  have h := @zero_le_weight (Fin (r + 2)) _ a b j hj
  exact V.2 (i := b) (j := j) (by change -weight a b j < -weight a b b; simp [hab]; omega)

variable (r) in
private def flagMiddleMap : flagAlgebra r →ₐ[ℂ] Matrix Mid Mid ℂ where
  toFun V := (V : Mat).toBlock mid mid
  map_one' := Matrix.toBlock_one_self _
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' V W := by
    change ((V : Mat) * W).toBlock mid mid =
      (V : Mat).toBlock mid mid * (W : Mat).toBlock mid mid
    rw [Matrix.toBlock_mul_eq_add mid mid mid, add_eq_left]
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hk : (k : Fin (r + 2)) = a ∨ (k : Fin (r + 2)) = b := by
      simpa only [not_and_or, not_ne_iff] using k.2
    simp only [Matrix.toBlock_apply]
    rcases hk with hk | hk
    · rw [hk, flag_first_zero V i.2.1, zero_mul]
    · rw [hk, flag_last_zero W j.2.2, mul_zero]
  commutes' z := by
    ext i j
    change (algebraMap ℂ Mat z) i j = (algebraMap ℂ (Matrix Mid Mid ℂ) z) i j
    simp [Matrix.algebraMap_matrix_apply, Subtype.ext_iff]

variable (r) in
private def flagFirstMap : flagAlgebra r →ₐ[ℂ] ℂ where
  toFun V := (V : Mat) a a
  map_one' := Matrix.one_apply_eq _
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' V W := by
    change ((V : Mat) * W) a a = (V : Mat) a a * (W : Mat) a a
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · intro i _ hi
      rw [flag_first_zero W hi, mul_zero]
    · simp
  commutes' z := by
    change (algebraMap ℂ Mat z) a a = z
    simp [Matrix.algebraMap_matrix_apply]

private theorem exp_flag_blocks {V : Mat} (hV : V ∈ flagAlgebra r) :
    (NormedSpace.exp V).toBlock mid mid = NormedSpace.exp (V.toBlock mid mid) ∧
      NormedSpace.exp V a a = Complex.exp (V a a) := by
  let U : flagAlgebra r := ⟨V, hV⟩
  let _ : NormedAlgebra ℚ (flagAlgebra r) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp (flagAlgebra r).val continuous_subtype_val U
  refine ⟨?_, ?_⟩
  · have hm : Continuous (flagMiddleMap r) :=
      continuous_subtype_val.matrix_submatrix Subtype.val Subtype.val
    calc
      _ = flagMiddleMap r (NormedSpace.exp U) :=
        congrArg (fun Z : Mat => Z.toBlock mid mid) h.symm
      _ = _ := NormedSpace.map_exp (flagMiddleMap r) hm U
  · have ha : Continuous (flagFirstMap r) :=
      (continuous_apply a).comp ((continuous_apply a).comp continuous_subtype_val)
    rw [Complex.exp_eq_exp_ℂ]
    calc
      _ = flagFirstMap r (NormedSpace.exp U) := congrArg (fun Z : Mat => Z a a) h.symm
      _ = _ := NormedSpace.map_exp (flagFirstMap r) ha U

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "Places" => E →+* ℝ
local notation "place" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => Points σ ℝ
local notation "H" => HarrisRealGroup (r + 2) Places place
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "Pₘ" => harrisIsotropicLineStabilizer (I := Places) (d := place) hr
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "e" => D.realMatrixEquiv C
local notation "X" => harrisRealSplitGenerator D C

private local instance : Fintype Places := Fintype.ofFinite Places
private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B

private def parabolicChart : P →* Pₘ where
  toFun p := ⟨chart (p : G), p.property⟩
  map_one' := Subtype.ext (map_one chart)
  map_mul' p q := Subtype.ext (_root_.map_mul chart (p : G) (q : G))

private theorem continuous_parabolicChart : Continuous (parabolicChart D C) := by
  have h : Continuous e := IsModuleTopology.continuous_of_linearMap (D.realMatrixEquiv C).toLinearMap
  have hc : Continuous chart :=
    (((h.units_map _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  exact (hc.comp continuous_subtype_val).subtype_mk _

/-- The isotropic-line scalar, multiplier, middle block, and other real blocks. -/
def harrisRealParabolicProjection :
    P →* ℂˣ × ℝˣ × (Matrix Mid Mid ℂ)ˣ × ({i : Places // i ≠ place} → Matˣ) :=
  ((harrisIsotropicLineCharacter hr).comp (parabolicChart D C)).prod
    (((Points.multiplier σ ℝ).comp (Subgroup.subtype P)).prod
      (((harrisParabolicMiddleBlock (r := r)).comp (parabolicChart D C)).prod
        (MonoidHom.pi fun i => (harrisMatrixAt i.1).comp
          ((Subgroup.subtype Pₘ).comp (parabolicChart D C)))))

theorem continuous_harrisRealParabolicProjection :
    Continuous (harrisRealParabolicProjection D C) := by
  have h := continuous_parabolicChart D C
  exact ((continuous_harrisIsotropicLineCharacter hr).comp h).prodMk
    (((Points.continuous_multiplier σ ℝ).comp continuous_subtype_val).prodMk
      ((continuous_harrisParabolicMiddleBlock.comp h).prodMk
        (continuous_pi fun i => (continuous_harrisMatrixAt i.1).comp (continuous_subtype_val.comp h))))

private theorem splitGenerator_matrix (i : Places) :
    e (X : B) i = Pi.single (M := fun _ : Places => Mat) place
      (wittConjugation hab (splitElement a b)) i := by
  have h := congrArg (fun Z : D.complexLieAlgebra => (D.complexLieChartEquiv C Z).matrices i)
    (harrisRealSplitGenerator_complex D C)
  simpa only [D.complexLieChartEquiv_tmul C, one_smul, HarrisLieAlgebra.matrices_mk,
    CentralSimpleUnitaryData.harrisActualWittLie, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    LieEquiv.apply_symm_apply, harrisWittLie_matrices] using h

private theorem positiveGenerator_other {Y : D.realLieAlgebra}
    (hY : HarrisRealPositiveDirection D C Y) (i : Places) (hi : i ≠ place) :
    e (Y : B) i = 0 := by
  obtain ⟨k, hk, h⟩ := hY
  have h' := congrArg (fun Z : D.realLieAlgebra => e (Z : B) i) h
  change e ((X : B) * Y - (Y : B) * X) i = e (k • (Y : B)) i at h'
  rw [map_sub, _root_.map_mul, _root_.map_mul, map_smul, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
    Pi.smul_apply, splitGenerator_matrix D C i, Pi.single_eq_of_ne hi,
    zero_mul, mul_zero, sub_zero] at h'
  exact (smul_eq_zero.mp h'.symm).resolve_left hk.ne'

private theorem parabolicChart_exp_matrix {p : P} {Y : D.realLieAlgebra}
    (hp : (p : G) = D.pointsExp C Y) (i : Places) :
    (harrisMatrixAt i (parabolicChart D C p : H) : Mat) =
      NormedSpace.exp (e (Y : B) i) := by
  change (harrisMatrixAt i (chart (p : G)) : Mat) = _
  rw [hp]
  change e (D.realExp C Y) i = _
  rw [D.realMatrixEquiv_realExp C, Pi.exp_def]

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem wittParabolic_first_eq_line (p : Pₘ) :
    harrisWittParabolicMatrix p a a = (harrisIsotropicLineCharacter hr p : ℂ) := by
  have hcol : wittBasis hab (Pi.single a (1 : ℂ)) = harrisIsotropicColumn hr := by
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
  have h : wittBasis hab (harrisWittParabolicMatrix p *ᵥ Pi.single a 1) =
      (harrisMatrixAt place (p : H) : Mat) *ᵥ wittBasis hab (Pi.single a 1) := by
    let V := harrisWittParabolicMatrix p
    have hV : wittConjugation hab V = (harrisMatrixAt place (p : H) : Mat) :=
      (wittConjugation hab).apply_symm_apply _
    rw [← hV]
    change _ = Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm
      ((wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' V))) _
    simp only [AlgEquiv.apply_symm_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]
    rfl
  rw [hcol, harrisIsotropicLineCharacter_smul, ← hcol, ← map_smul] at h
  have he := (wittBasis hab).injective h
  rw [Matrix.mulVec_single_one] at he
  simpa only [Matrix.col_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    using congrFun he a

private theorem exp_projection_blocks {p : P} {Y : D.realLieAlgebra}
    (hp : (p : G) = D.pointsExp C Y) {z : ℂ}
    (hY : (wittConjugation hab).symm (e (Y : B) place) ∈ flagAlgebra r)
    (hm : ((wittConjugation hab).symm (e (Y : B) place)).toBlock mid mid = 0)
    (ha : (wittConjugation hab).symm (e (Y : B) place) a a = z) :
    ((harrisRealParabolicProjection D C p).1 : ℂ) = Complex.exp z ∧
      (harrisRealParabolicProjection D C p).2.2.1 = 1 := by
  let p' := parabolicChart D C p
  have hw : harrisWittParabolicMatrix p' =
      NormedSpace.exp ((wittConjugation hab).symm (e (Y : B) place)) := by
    exact (congrArg (wittConjugation hab).symm (parabolicChart_exp_matrix D C hp place)).trans
      (NormedSpace.map_exp (wittConjugation hab).symm
        (wittConjugation hab).symm.toLinearMap.continuous_of_finiteDimensional _)
  obtain ⟨he, he'⟩ := exp_flag_blocks hY
  constructor
  · change (harrisIsotropicLineCharacter hr p' : ℂ) = _
    rw [← wittParabolic_first_eq_line D C p', hw, he', ha]
  · change harrisParabolicMiddleBlock p' = 1
    apply Units.ext
    change (harrisParabolicMiddleBlock p' : Matrix Mid Mid ℂ) = 1
    rw [harrisParabolicMiddleBlock_val, hw]
    change (NormedSpace.exp ((wittConjugation hab).symm (e (Y : B) place))).toBlock mid mid = 1
    rw [he, hm, NormedSpace.exp_zero]

/-- Positive exponentials have identity projection. At the split exponential
only the isotropic-line scalar is nontrivial. -/
def HarrisRealParabolicProjectionStatement : Prop :=
  (∀ (Y : D.realLieAlgebra) (hY : HarrisRealPositiveDirection D C Y) (t : ℝ),
    harrisRealParabolicProjection D C (harrisRealPositivePoint D C hY t) = 1) ∧
  (∀ t : ℝ, harrisRealParabolicProjection D C (harrisRealSplitPoint D C t) =
    (Units.mk0 (Complex.exp (t : ℂ)) (Complex.exp_ne_zero _), 1, 1, 1))

theorem harrisRealParabolicProjectionStatement : HarrisRealParabolicProjectionStatement D C := by
  constructor
  · intro Y hY t
    let p := harrisRealPositivePoint D C hY t
    let V := (wittConjugation hab).symm (e (Y : B) place)
    have hv := mem_positive.mp (harrisRealPositive_mem_wittPositive D C hY)
    have ht : (wittConjugation hab).symm (e ((t • Y : D.realLieAlgebra) : B) place) =
        t • V := by
      rw [show ((t • Y : D.realLieAlgebra) : B) = t • (Y : B) from rfl, map_smul, Pi.smul_apply]
      exact (wittConjugation hab).symm.toLinearMap.map_smul_of_tower t _
    have hz {i j : Fin (r + 2)} (hij : weight a b i ≤ weight a b j) : (t • V) i j = 0 := by
      rw [Matrix.smul_apply, show V i j = 0 from hv i j hij, smul_zero]
    have hflag : t • V ∈ flagAlgebra r := fun _ _ h => hz (neg_lt_neg_iff.mp h).le
    have hmid : (t • V).toBlock mid mid = 0 := by
      ext i j
      exact hz (by rw [middle_weight i, middle_weight j])
    obtain ⟨ha, hm⟩ := exp_projection_blocks D C (p := p) (Y := t • Y) (z := 0) rfl
      (by rw [ht]; exact hflag) (by rw [ht, hmid]) (by rw [ht]; exact hz le_rfl)
    refine Prod.ext (Units.ext (ha.trans Complex.exp_zero)) (Prod.ext ?_ (Prod.ext hm ?_))
    · exact (harrisPositiveExponential D C Y hY t).1
    · funext i
      apply Units.ext
      change (harrisMatrixAt i.1 (parabolicChart D C p : H) : Mat) = 1
      rw [parabolicChart_exp_matrix D C (Y := t • Y) rfl,
        show ((t • Y : D.realLieAlgebra) : B) = t • (Y : B) from rfl, map_smul, Pi.smul_apply,
        positiveGenerator_other D C hY i.1 i.2, smul_zero, NormedSpace.exp_zero]
  · intro t
    let p := harrisRealSplitPoint D C t
    have ht : (wittConjugation hab).symm (e ((t • X : D.realLieAlgebra) : B) place) =
        t • splitElement a b := by
      rw [show ((t • X : D.realLieAlgebra) : B) = t • (X : B) from rfl, map_smul, Pi.smul_apply,
        splitGenerator_matrix D C place, Pi.single_eq_same,
        show (wittConjugation hab).symm (t • wittConjugation hab (splitElement a b)) =
          t • (wittConjugation hab).symm (wittConjugation hab (splitElement a b)) from
          (wittConjugation hab).symm.toLinearMap.map_smul_of_tower t _,
        AlgEquiv.symm_apply_apply]
    have hflag : t • splitElement a b ∈ flagAlgebra r := by
      change (t • splitElement a b).BlockTriangular _
      rw [splitElement, ← Matrix.diagonal_smul]
      exact Matrix.blockTriangular_diagonal _
    have hmid : (t • splitElement a b).toBlock mid mid = 0 := by
      ext i j
      change (t • splitElement a b) i.1 j.1 = 0
      rw [Matrix.smul_apply, splitElement, Matrix.diagonal_apply, middle_weight i]
      simp
    have ha : (t • splitElement a b) a a = (t : ℂ) := by
      simp [splitElement, Algebra.smul_def]
    obtain ⟨he, hm⟩ := exp_projection_blocks D C (p := p) (Y := t • X) rfl
      (by rw [ht]; exact hflag) (by rw [ht, hmid]) (by rw [ht, ha])
    refine Prod.ext (Units.ext he) (Prod.ext (harrisRealSplitExp_multiplier D C t) (Prod.ext hm ?_))
    funext i
    apply Units.ext
    change (harrisMatrixAt i.1 (parabolicChart D C p : H) : Mat) = 1
    rw [parabolicChart_exp_matrix D C (Y := t • X) rfl,
      show ((t • X : D.realLieAlgebra) : B) = t • (X : B) from rfl, map_smul, Pi.smul_apply,
      splitGenerator_matrix D C i.1, Pi.single_eq_of_ne i.2, smul_zero, NormedSpace.exp_zero]

end Langlands.Shimura.KottwitzReal
