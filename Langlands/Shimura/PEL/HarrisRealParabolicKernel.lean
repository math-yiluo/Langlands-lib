import Langlands.Shimura.PEL.HarrisRealParabolicLog

/-! # Generation of the real parabolic projection kernel -/

noncomputable section

open NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem split_matrix_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} {U : Matrix ι ι ℂ} (hU : U ∈ positive a b) :
    ⁅splitElement a b, ⁅splitElement a b, U⁆⁆ =
      (3 : ℝ) • ⁅splitElement a b, U⁆ - (2 : ℝ) • U := by
  ext i j
  let k := weight a b i - weight a b j
  simp only [lie_splitElement_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
  change (k : ℂ) * ((k : ℂ) * U i j) = (3 : ℂ) * ((k : ℂ) * U i j) - (2 : ℂ) * U i j
  by_cases hk : k ≤ 0
  · have hh : weight a b i ≤ weight a b j := by omega
    rw [mem_positive.mp hU i j hh]
    simp
  · have hhi := weight_le_one a b i
    have hlo := neg_one_le_weight a b j
    obtain h | h : k = 1 ∨ k = 2 := by omega
    all_goals
      rw [h]
      push_cast
      ring

private theorem split_matrix_lie_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} {U : Matrix ι ι ℂ} (hU : U ∈ positive a b) :
    ⁅splitElement a b, U⁆ ∈ positive a b := by
  apply mem_positive.mpr
  intro i j hij
  rw [lie_splitElement_apply, mem_positive.mp hU i j hij, mul_zero]

variable {r : ℕ}

local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "hr" => Nat.succ_pos r
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "Places" => E →+* ℝ
local notation "place" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "τ" => AlgebraInvolution.baseChange σ ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "e" => D.realMatrixEquiv C
local notation "π" => harrisRealParabolicProjection D C
local notation "X" => harrisRealSplitGenerator D C

private def lieMatrix (f : B →ₐ[ℝ] Mat) : D.realLieAlgebra →ₗ[ℝ] Mat where
  toFun Y := f (Y : B)
  map_add' Y Z := map_add f (Y : B) (Z : B)
  map_smul' c Y := map_smul f c (Y : B)

omit [IsScalarTower E F A] in
private theorem lieMatrix_bracket (f : B →ₐ[ℝ] Mat) (Y Z : D.realLieAlgebra) :
    lieMatrix D f ⁅Y, Z⁆ = ⁅lieMatrix D f Y, lieMatrix D f Z⁆ := by
  change f ((Y : B) * (Z : B) - (Z : B) * (Y : B)) =
    f (Y : B) * f (Z : B) - f (Z : B) * f (Y : B)
  rw [map_sub, map_mul, map_mul]

private def placeLie (i : Places) : D.realLieAlgebra →ₗ[ℝ] Mat :=
  lieMatrix D ((Pi.evalAlgHom ℝ (fun _ : Places => Mat) i).comp (e).toAlgHom)

private def wittLie : D.realLieAlgebra →ₗ[ℝ] Mat :=
  lieMatrix D (harrisRealWittEvaluation D C)

local notation "W" => wittLie D C
local notation "L" => placeLie D C

private theorem placeLie_bracket (i : Places) (Y Z : D.realLieAlgebra) :
    L i ⁅Y, Z⁆ = ⁅L i Y, L i Z⁆ := lieMatrix_bracket D _ Y Z

private theorem wittLie_bracket (Y Z : D.realLieAlgebra) :
    W ⁅Y, Z⁆ = ⁅W Y, W Z⁆ := lieMatrix_bracket D _ Y Z

private theorem wittLie_split : W X = splitElement a b := by
  have h := congrArg (fun Z : D.complexLieAlgebra => (D.complexLieChartEquiv C Z).matrices place)
    (harrisRealSplitGenerator_complex D C)
  have he : e (X : B) place = wittConjugation hab (splitElement a b) := by
    simpa only [D.complexLieChartEquiv_tmul C, one_smul, HarrisLieAlgebra.matrices_mk,
      CentralSimpleUnitaryData.harrisActualWittLie, LieHom.comp_apply, LieEquiv.coe_toLieHom,
      LieEquiv.apply_symm_apply, harrisWittLie_matrices, Pi.single_eq_same] using h
  change harrisRealWittEvaluation D C (X : B) = _
  rw [harrisRealWittEvaluation_apply, he, AlgEquiv.symm_apply_apply]

private theorem realLie_eq_of_coords {U V : D.realLieAlgebra}
    (hw : W U = W V) (ho : ∀ i : Places, i ≠ place → L i U = L i V) : U = V := by
  apply Subtype.ext
  apply (e).injective
  funext i
  by_cases hi : i = place
  · subst i
    exact (wittConjugation hab).symm.injective hw
  · exact ho i hi

/-- Real Lie elements supported in the positive Witt grading at the distinguished place. -/
def harrisRealWittPositive : LieSubalgebra ℝ D.realLieAlgebra where
  carrier := {Y | W Y ∈ positive a b ∧ ∀ i : Places, i ≠ place → L i Y = 0}
  zero_mem' := by simp
  add_mem' {Y Z} hY hZ := by
    obtain ⟨hY, hoY⟩ := hY
    obtain ⟨hZ, hoZ⟩ := hZ
    exact ⟨by rw [map_add]; exact (positive a b).add_mem hY hZ,
      fun i hi => by rw [map_add, hoY i hi, hoZ i hi, add_zero]⟩
  smul_mem' c Y hY := by
    obtain ⟨hY, ho⟩ := hY
    exact ⟨by rw [map_smul]; exact (positive a b).smul_mem (algebraMap ℝ ℂ c) hY,
      fun i hi => by rw [map_smul, ho i hi, smul_zero]⟩
  lie_mem' {Y Z} hY hZ := by
    obtain ⟨hY, hoY⟩ := hY
    obtain ⟨hZ, _⟩ := hZ
    exact ⟨by rw [wittLie_bracket]; exact (positive a b).lie_mem hY hZ,
      fun i hi => by rw [placeLie_bracket, hoY i hi, zero_lie]⟩

theorem mem_harrisRealWittPositive_iff (Y : D.realLieAlgebra) :
    Y ∈ harrisRealWittPositive D C ↔ harrisRealWittEvaluation D C (Y : B) ∈ positive a b ∧
      ∀ i : Places, i ≠ place → e (Y : B) i = 0 := Iff.rfl

private theorem split_lie_mem {Y : D.realLieAlgebra} (hY : Y ∈ harrisRealWittPositive D C) :
    ⁅X, Y⁆ ∈ harrisRealWittPositive D C := by
  obtain ⟨hm, ho⟩ := (mem_harrisRealWittPositive_iff D C Y).mp hY
  refine ⟨?_, ?_⟩
  · change W ⁅X, Y⁆ ∈ positive a b
    rw [wittLie_bracket, wittLie_split D C]
    exact split_matrix_lie_mem hm
  · intro i hi
    change L i ⁅X, Y⁆ = 0
    have hy : L i Y = 0 := ho i hi
    rw [placeLie_bracket, hy, lie_zero]

private theorem split_lie_quadratic {Y : D.realLieAlgebra} (hY : Y ∈ harrisRealWittPositive D C) :
    ⁅X, ⁅X, Y⁆⁆ = (3 : ℝ) • ⁅X, Y⁆ - (2 : ℝ) • Y := by
  obtain ⟨hm, ho⟩ := (mem_harrisRealWittPositive_iff D C Y).mp hY
  apply realLie_eq_of_coords D C
  · simp only [wittLie_bracket, map_sub, map_smul, wittLie_split D C]
    exact split_matrix_quadratic hm
  · intro i hi
    have hy : L i Y = 0 := ho i hi
    simp only [placeLie_bracket, map_sub, map_smul, hy, lie_zero, smul_zero, sub_zero]

private theorem lie_eq_zero_of_weight_three {Y : D.realLieAlgebra}
    (hY : Y ∈ harrisRealWittPositive D C) (h : ⁅X, Y⁆ = (3 : ℝ) • Y) : Y = 0 := by
  have hzero : (2 : ℝ) • Y = 0 := by
    calc
      _ = (3 : ℝ) • ⁅X, Y⁆ - ⁅X, ⁅X, Y⁆⁆ := by rw [split_lie_quadratic D C hY]; abel
      _ = 0 := by
        have hh : ⁅X, ⁅X, Y⁆⁆ = (3 : ℝ) • ((3 : ℝ) • Y) := by
          conv_lhs => arg 2; rw [h]
          rw [lie_smul, h]
        rw [hh, h]
        module
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- The kernel of the real parabolic projection is the set of products of two
exponentials of real positive root vectors. -/
def HarrisRealParabolicKernelStatement : Prop :=
  ∀ p : P, π p = 1 ↔ ∃ (Y₁ Y₂ : D.realLieAlgebra)
    (h₁ : HarrisRealPositiveDirection D C Y₁) (h₂ : HarrisRealPositiveDirection D C Y₂),
      p = harrisRealPositivePoint D C h₁ 1 * harrisRealPositivePoint D C h₂ 1

set_option maxHeartbeats 800000 in
theorem harrisRealParabolicKernelStatement : HarrisRealParabolicKernelStatement D C := by
  intro p
  constructor
  · intro hp
    obtain ⟨Y, he, hm, ho⟩ := harrisRealParabolicKernelLogStatement D C p hp
    have hY : Y ∈ harrisRealWittPositive D C := (mem_harrisRealWittPositive_iff D C Y).mpr ⟨hm, ho⟩
    let Y₁ : D.realLieAlgebra := (2 : ℝ) • Y - ⁅X, Y⁆
    let Y₂ : D.realLieAlgebra := ⁅X, Y⁆ - Y
    have hquad := split_lie_quadratic D C hY
    have h₁ : ⁅X, Y₁⁆ = Y₁ := by
      dsimp only [Y₁]
      rw [lie_sub, lie_smul, hquad]
      module
    have h₂ : ⁅X, Y₂⁆ = (2 : ℝ) • Y₂ := by
      dsimp only [Y₂]
      rw [lie_sub, hquad]
      module
    have hm₁ : Y₁ ∈ harrisRealWittPositive D C :=
      (harrisRealWittPositive D C).sub_mem ((harrisRealWittPositive D C).smul_mem _ hY)
        (split_lie_mem D C hY)
    have hm₂ : Y₂ ∈ harrisRealWittPositive D C :=
      (harrisRealWittPositive D C).sub_mem (split_lie_mem D C hY) hY
    have hc : ⁅Y₁, Y₂⁆ = 0 := by
      apply lie_eq_zero_of_weight_three D C ((harrisRealWittPositive D C).lie_mem hm₁ hm₂)
      rw [leibniz_lie, h₁, h₂, lie_smul]
      module
    have hcomm : Commute (Y₁ : B) (Y₂ : B) := by
      apply sub_eq_zero.mp
      exact congrArg Subtype.val hc
    have hadd : Y₁ + Y₂ = Y := by dsimp only [Y₁, Y₂]; module
    refine ⟨Y₁, Y₂, ⟨1, by norm_num, by rw [one_smul]; exact h₁⟩,
      ⟨2, by norm_num, h₂⟩, ?_⟩
    apply Subtype.ext
    change (p : G) = D.pointsExp C (1 • Y₁) * D.pointsExp C (1 • Y₂)
    rw [one_smul, one_smul, ← he]
    apply (τ).underlyingUnit_injective D.injective_algebraMap_real
    apply Units.ext
    change D.realExp C (Y : B) = D.realExp C (Y₁ : B) * D.realExp C (Y₂ : B)
    rw [← D.realExp_add_of_commute C hcomm]
    exact congrArg (fun V : D.realLieAlgebra => D.realExp C (V : B)) hadd.symm
  · rintro ⟨Y₁, Y₂, h₁, h₂, rfl⟩
    have h := (harrisRealParabolicProjectionStatement D C).1
    rw [map_mul, h Y₁ h₁ 1, h Y₂ h₂ 1, one_mul]

end Langlands.Shimura.KottwitzReal
