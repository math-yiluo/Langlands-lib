import Langlands.Shimura.PEL.HarrisRealParabolicProjection
import Langlands.Shimura.Unitary.HarrisWittParabolicKernel

/-! # The unipotent logarithm of the real parabolic projection kernel -/

noncomputable section

open NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem product_eq_zero_of_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} {U V : Matrix ι ι ℂ} (hU : U ∈ positive a b) (hV : V ∈ positive a b)
    {i j : ι} (h : weight a b i ≤ weight a b j + 1) : (U * V) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : weight a b i ≤ weight a b k
  · rw [mem_positive.mp hU i k hk, zero_mul]
  · have hk' : weight a b k ≤ weight a b j := by omega
    rw [mem_positive.mp hV k j hk', mul_zero]

private theorem square_mem_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} {U : Matrix ι ι ℂ} (hU : U ∈ positive a b) : U ^ 2 ∈ positive a b := by
  apply mem_positive.mpr
  intro i j h
  rw [pow_two]
  exact product_eq_zero_of_weight hU hU (by omega)

private theorem cube_eq_zero_of_mem_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} {U : Matrix ι ι ℂ} (hU : U ∈ positive a b) : U ^ 3 = 0 := by
  rw [pow_succ, pow_two]
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : weight a b k ≤ weight a b j
  · rw [mem_positive.mp hU k j hk, mul_zero]
  · have hlo := neg_one_le_weight a b j
    have hhi := weight_le_one a b i
    rw [product_eq_zero_of_weight hU hU (by omega), zero_mul]

private theorem exp_of_cube_zero {R : Type*} [Ring R] [Algebra ℝ R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (U : R) (hU : U ^ 3 = 0) : NormedSpace.exp U = 1 + U + (1 / 2 : ℝ) • U ^ 2 := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  change (∑' n : ℕ, (↑n.factorial : ℝ)⁻¹ • U ^ n) = _
  rw [tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  · intro j hj
    have hle : 3 ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    rw [pow_eq_zero_of_le hle hU, smul_zero]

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
local notation "H" => HarrisRealGroup (r + 2) Places place
local notation "e" => D.realMatrixEquiv C
local notation "π" => harrisRealParabolicProjection D C

private local instance : Fintype Places := Fintype.ofFinite Places

private def realMatrixAt (i : Places) : B →ₐ[ℝ] Mat :=
  (Pi.evalAlgHom ℝ (fun _ : Places => Mat) i).comp (e).toAlgHom

/-- Evaluate at the distinguished real place and express the result in the Witt basis. -/
def harrisRealWittEvaluation : B →ₐ[ℝ] Mat :=
  ((wittConjugation hab).symm.restrictScalars ℝ).toAlgHom.comp (realMatrixAt D C place)

theorem harrisRealWittEvaluation_apply (u : B) :
    harrisRealWittEvaluation D C u = (wittConjugation hab).symm (e u place) := rfl

private theorem kernel_strict (p : P) (hp : π p = 1) :
    let T := ((p : G).val.1 : B) - 1
    harrisRealWittEvaluation D C T ∈ positive a b ∧
      ∀ i : Places, i ≠ place → realMatrixAt D C i T = 0 := by
  let p' : harrisIsotropicLineStabilizer (I := Places) (d := place) hr :=
    ⟨C.realSimilitudesEquiv D.totallyRealBasis (p : G), p.property⟩
  have hl : harrisIsotropicLineCharacter hr p' = 1 := congrArg (fun q => q.1) hp
  have hν : (p : G).val.2 = 1 := congrArg (fun q => q.2.1) hp
  have hm : harrisParabolicMiddleBlock p' = 1 := congrArg (fun q => q.2.2.1) hp
  have hν' : (p' : H).val.2 = 1 :=
    (C.realSimilitudesEquiv_multiplier D.totallyRealBasis (p : G)).trans hν
  dsimp only
  constructor
  · rw [map_sub, map_one]
    exact harrisWittParabolicKernelStatement p' hl hν' hm
  · intro i hi
    have he : harrisMatrixAt i (p' : H) = 1 := congrArg (fun q => q.2.2.2 ⟨i, hi⟩) hp
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg (fun U : Matˣ => (U : Mat)) he

private theorem cube_eq_zero_of_strict {T : B}
    (hT : harrisRealWittEvaluation D C T ∈ positive a b)
    (hother : ∀ i : Places, i ≠ place → realMatrixAt D C i T = 0) : T ^ 3 = 0 := by
  apply (e).injective
  funext i
  by_cases hi : i = place
  · subst i
    apply (wittConjugation hab).symm.injective
    change harrisRealWittEvaluation D C (T ^ 3) = harrisRealWittEvaluation D C 0
    rw [map_pow, map_zero]
    exact cube_eq_zero_of_mem_positive hT
  · change realMatrixAt D C i (T ^ 3) = realMatrixAt D C i 0
    rw [map_pow, map_zero, hother i hi, zero_pow (by decide : (3 : ℕ) ≠ 0)]

private theorem inverse_polynomial (g : Bˣ) (hT : ((g : B) - 1) ^ 3 = 0) :
    (↑g⁻¹ : B) = 1 - ((g : B) - 1) + ((g : B) - 1) ^ 2 := by
  let T := (g : B) - 1
  have hg : (g : B) = 1 + T := by dsimp [T]; abel
  apply Units.inv_eq_of_mul_eq_one_right
  change (g : B) * (1 - T + T ^ 2) = 1
  rw [hg]
  calc
    _ = 1 + T ^ 3 := by noncomm_ring
    _ = 1 := by rw [show T ^ 3 = 0 from hT, add_zero]

omit [IsScalarTower E F A] in
private theorem logarithm_skew (g : G) (hν : g.val.2 = 1)
    (hT : ((g.val.1 : B) - 1) ^ 3 = 0) :
    let T := (g.val.1 : B) - 1
    let Y := T - (1 / 2 : ℝ) • T ^ 2
    Y + τ Y = 0 := by
  let T := (g.val.1 : B) - 1
  have hT' : T ^ 3 = 0 := hT
  have hτ : τ T = -T + T ^ 2 := by
    change τ ((g.val.1 : B) - 1) = _
    rw [(τ).linear.map_sub, (τ).apply_one, AlgebraInvolution.apply_of_mem_similitudes g,
      hν, Units.val_one, one_smul, inverse_polynomial g.val.1 hT]
    change 1 - T + T ^ 2 - 1 = -T + T ^ 2
    abel
  have hτ₂ : τ (T ^ 2) = T ^ 2 := by
    calc
      τ (T ^ 2) = τ T * τ T := by rw [pow_two, (τ).apply_mul]
      _ = T ^ 2 - 2 * T ^ 3 + T ^ 4 := by rw [hτ]; noncomm_ring
      _ = _ := by
        rw [hT', pow_eq_zero_of_le (by decide : 3 ≤ 4) hT']
        simp
  change T - (1 / 2 : ℝ) • T ^ 2 + τ (T - (1 / 2 : ℝ) • T ^ 2) = 0
  rw [(τ).linear.map_sub, (τ).apply_smul, hτ, hτ₂]
  module

private theorem logarithm_square {R : Type*} [Ring R] [Algebra ℝ R] {T : R}
    (hT : T ^ 3 = 0) : (T - (1 / 2 : ℝ) • T ^ 2) ^ 2 = T ^ 2 := by
  have h₂₁ : T ^ 2 * T = 0 := by rw [← pow_succ]; exact hT
  have h₁₂ : T * T ^ 2 = 0 := by rw [← pow_succ']; exact hT
  have h₂₂ : T ^ 2 * T ^ 2 = 0 := by
    rw [← pow_add]; exact pow_eq_zero_of_le (by decide : 3 ≤ 4) hT
  rw [pow_two (T - _)]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, h₂₁, h₁₂, h₂₂, smul_zero, sub_zero]
  exact (pow_two T).symm

private theorem realExp_logarithm {T : B} (hT : T ^ 3 = 0) :
    D.realExp C (T - (1 / 2 : ℝ) • T ^ 2) = 1 + T := by
  apply (e).injective
  rw [D.realMatrixEquiv_realExp C, map_sub, map_smul, map_pow, map_add, map_one]
  let U := e T
  let L := U - (1 / 2 : ℝ) • U ^ 2
  have hU : U ^ 3 = 0 := by
    change (e T) ^ 3 = 0
    rw [← map_pow, hT, map_zero]
  have hL₂ : L ^ 2 = U ^ 2 := logarithm_square hU
  have hL₃ : L ^ 3 = 0 := by
    rw [pow_succ, hL₂]
    change U ^ 2 * (U - (1 / 2 : ℝ) • U ^ 2) = 0
    rw [mul_sub, ← pow_succ, mul_smul_comm, ← pow_add, hU,
      pow_eq_zero_of_le (by decide : 3 ≤ 4) hU, smul_zero, sub_zero]
  calc
    NormedSpace.exp L = 1 + L + (1 / 2 : ℝ) • L ^ 2 := exp_of_cube_zero L hL₃
    _ = 1 + U := by
      rw [hL₂]
      dsimp [L]
      abel

/-- Every point of the real parabolic projection kernel is an exponential whose
logarithm has positive Witt support and vanishes at the other places. -/
def HarrisRealParabolicKernelLogStatement : Prop :=
  ∀ p : P, π p = 1 → ∃ Y : D.realLieAlgebra, D.pointsExp C Y = (p : G) ∧
    harrisRealWittEvaluation D C (Y : B) ∈ positive a b ∧
      ∀ i : Places, i ≠ place → e (Y : B) i = 0

theorem harrisRealParabolicKernelLogStatement : HarrisRealParabolicKernelLogStatement D C := by
  intro p hp
  let g : G := p
  let T : B := (g.val.1 : B) - 1
  obtain ⟨hm, ho⟩ := kernel_strict D C p hp
  have hT : T ^ 3 = 0 := cube_eq_zero_of_strict D C hm ho
  have hν : g.val.2 = 1 := congrArg (fun q => q.2.1) hp
  let Y : D.realLieAlgebra :=
    ⟨T - (1 / 2 : ℝ) • T ^ 2,
      ((τ).mem_similitudeLieAlgebra_iff _).mpr ⟨0, by
        rw [map_zero]; exact logarithm_skew D g hν hT⟩⟩
  refine ⟨Y, ?_, ?_, ?_⟩
  · apply (τ).underlyingUnit_injective D.injective_algebraMap_real
    apply Units.ext
    change D.realExp C (T - (1 / 2 : ℝ) • T ^ 2) = (g.val.1 : B)
    rw [realExp_logarithm D C hT]
    dsimp [T]
    abel
  · change harrisRealWittEvaluation D C (T - (1 / 2 : ℝ) • T ^ 2) ∈ positive a b
    rw [map_sub, map_smul, map_pow]
    exact (positive a b).sub_mem hm
      ((positive a b).smul_mem (algebraMap ℝ ℂ (1 / 2)) (square_mem_positive hm))
  · intro i hi
    change realMatrixAt D C i (T - (1 / 2 : ℝ) • T ^ 2) = 0
    have hz : realMatrixAt D C i T = 0 := ho i hi
    simp only [map_sub, map_smul, map_pow, hz, zero_pow (by decide : (2 : ℕ) ≠ 0),
      smul_zero, sub_zero]

end Langlands.Shimura.KottwitzReal
