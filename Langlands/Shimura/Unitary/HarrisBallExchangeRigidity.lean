import Langlands.Shimura.Unitary.HarrisUnitarySimilitudeConjugation
import Langlands.Shimura.Unitary.HarrisCompactTensorDiscreteSeries

/-! # The rank-two ball discrete series and its exchange twist have no intertwiner

See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open Langlands.Archimedean
open Langlands.Representation.GLHighestWeight
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis.Meromorphic (piInclude piAssemble piAssemble_eq_sum)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If no nonzero operator intertwines `S₁` with `S₂`, then no nonzero operator intertwines
`1 ⊗ S₁` with `1 ⊗ S₂` on `ι`-tuples. -/
theorem eq_zero_of_mul_indexedMatrixTensorOperator_one {S₁ S₂ : E →L[ℂ] E}
    (h : ∀ B : E →L[ℂ] E, B * S₁ = S₂ * B → B = 0)
    {A : PiLp 2 (fun _ : ι => E) →L[ℂ] PiLp 2 (fun _ : ι => E)}
    (hA : A * indexedMatrixTensorOperator 1 S₁ = indexedMatrixTensorOperator 1 S₂ * A) :
    A = 0 := by
  have hB (i j : ι) :
      (PiLp.proj 2 (fun _ : ι => E) i).comp (A.comp (piInclude (Fib := fun _ : ι => E) j)) =
        0 := by
    apply h
    ext v
    have h1 := congrArg (fun T => T (piInclude (Fib := fun _ : ι => E) j v) i) hA
    simp only [mul_apply_eq_comp, indexedMatrixTensorOperator_one_left_piInclude,
      indexedMatrixTensorOperator_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
    simpa using h1
  have hid : (∑ j, (piInclude (Fib := fun _ : ι => E) j).comp
      (PiLp.proj 2 (fun _ : ι => E) j)) = ContinuousLinearMap.id ℂ _ := by
    rw [← piAssemble_eq_sum]
    ext x ω
    simp
  have hproj (i : ι) : (PiLp.proj 2 (fun _ : ι => E) i).comp A = 0 := by
    calc (PiLp.proj 2 (fun _ : ι => E) i).comp A
        = (PiLp.proj 2 (fun _ : ι => E) i).comp (A.comp (∑ j,
            (piInclude (Fib := fun _ : ι => E) j).comp (PiLp.proj 2 (fun _ : ι => E) j))) := by
          rw [hid]
          rfl
      _ = ∑ j, ((PiLp.proj 2 (fun _ : ι => E) i).comp
            (A.comp (piInclude (Fib := fun _ : ι => E) j))).comp
              (PiLp.proj 2 (fun _ : ι => E) j) := by
          simp only [ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_assoc]
      _ = 0 := by simp [hB]
  ext x i
  exact congrArg (fun T => T x) (hproj i)

end Langlands.Archimedean

namespace Langlands.Shimura

section Phase

variable {r : ℕ} (e : Fin r → ℕ) (s k : ℤ)

/-- The phase `diag(1, …, 1, u)` acts on the fiber of the dual Levi action by `u ^ k`. -/
theorem ballLeviDualAction_phase (u : ℂˣ) :
    (ballLeviDualAction e s k).toFun (ballPhaseMatrix r (u : ℂ)) = ((u ^ k : ℂˣ) : ℂ) • 1 := by
  have h1 : ballLevi (1 : Matrix (Fin r) (Fin r) ℂ) (u : ℂ) =
      ballLevi ((1 : (Matrix (Fin r) (Fin r) ℂ)ˣ) : Matrix (Fin r) (Fin r) ℂ) (u : ℂ) := rfl
  rw [ballPhaseMatrix_eq_ballLevi, h1, ballLeviDualAction_apply_block,
    ballLeviDualHighestWeightMatrix_val, inv_one, map_one, one_zpow, Units.val_one, mul_one,
    show (fun _ : Unit => ((1 : (Matrix (Fin r) (Fin r) ℂ)ˣ) : Matrix (Fin r) (Fin r) ℂ)) = 1
      from rfl, hwEval_one, Matrix.transpose_one, map_smul, ballLeviDualOperator_apply,
    mul_one, Units.mul_inv, map_one]

end Phase

section Rigidity

variable (wt : Fin 2 → ℤ) (hwt : Antitone wt) {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "W" => ballLeviDualSectionWeight (harrisBallWeightExponents wt)
  (harrisBallPositiveWeight wt 0) (harrisBallNegativeWeight wt) (harrisBallWeightBound wt hwt)
local notation "π" => harrisBallDiscreteSeries (m := 0) wt hwt (d := d)
local notation "Bs" => HarrisBallDiscreteSeriesSpace (m := 0) wt hwt

/-- In rank two the phase matrix is `diag(1, u)`. -/
theorem ballPhaseMatrix_one (u : ℂ) : ballPhaseMatrix 1 u = !![1, 0; 0, u] := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

/-- Integer powers of a unit of modulus one whose natural powers are distinct are
distinct. -/
private theorem zpow_eq_one_iff_of_pow_injective {u : ℂˣ}
    (hpow : Function.Injective (fun n : ℕ => (u : ℂ) ^ n)) {j : ℤ} (hj : u ^ j = 1) : j = 0 := by
  have hnat (N : ℕ) (hN : u ^ N = 1) : N = 0 := by
    have h := congrArg Units.val hN
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h
    exact hpow (show (u : ℂ) ^ N = (u : ℂ) ^ 0 by rw [h, pow_zero])
  rcases Int.eq_nat_or_neg j with ⟨N, rfl | rfl⟩
  · rw [zpow_natCast] at hj
    rw [hnat N hj, Nat.cast_zero]
  · rw [zpow_neg, inv_eq_one, zpow_natCast] at hj
    rw [hnat N hj, Nat.cast_zero, neg_zero]

private theorem norm_zpow_unit {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) (j : ℤ) :
    ‖((u ^ j : ℂˣ) : ℂ)‖ = 1 := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, hu, one_zpow]

private theorem inner_unit_smul_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a b : ℂˣ) (ha : ‖(a : ℂ)‖ = 1) (x y : E) :
    ⟪(a : ℂ) • x, (b : ℂ) • y⟫_ℂ = ((a⁻¹ * b : ℂˣ) : ℂ) * ⟪x, y⟫_ℂ := by
  simp only [inner_smul_left, inner_smul_right, ← mul_assoc, starRingEnd_apply]
  have ha' : star (a : ℂ) = (a : ℂ)⁻¹ := (Complex.inv_eq_conj ha).symm
  rw [ha', Units.val_mul, Units.val_inv_eq_inv_val, mul_comm (b : ℂ) ((a : ℂ)⁻¹)]

omit [Fintype I] in
set_option maxHeartbeats 1200000 in
/-- In rank two with a single place, the ball discrete series and its twist by the exchange
similitude admit no nonzero intertwiner along one compact element. -/
theorem exists_harrisBallDiscreteSeries_exchange_rigid (hplace : ∀ i : I, i = d) :
    ∃ k₀ : HarrisUnitaryGroup 2 I d, ∀ A : Bs →L[ℂ] Bs,
      A * π k₀ = π (harrisUnitaryConj (harrisExchangeSimilitude hplace) k₀) * A → A = 0 := by
  obtain ⟨u₀, hu, hpow⟩ := exists_unit_phase_injective_pow
  have hu₀ : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  obtain ⟨u, huv⟩ : ∃ u : ℂˣ, (u : ℂ) = u₀ := ⟨Units.mk0 u₀ hu₀, rfl⟩
  subst huv
  obtain ⟨k₀, hk₀⟩ : ballPhaseMatrix 1 (u : ℂ) ∈
      Set.range (ballUnitaryCompactMatrix (r := 1) (I := I) (d := d)) := by
    rw [range_ballUnitaryCompactMatrix]
    exact ballPhaseMatrix_mem_ballStabilizerSet hu
  refine ⟨k₀, fun A hA => ?_⟩
  obtain ⟨θk, hθk⟩ : ∃ x : HarrisUnitaryGroup 2 I d,
      x = harrisUnitaryConj (harrisExchangeSimilitude hplace) (k₀ : HarrisUnitaryGroup 2 I d) :=
    ⟨_, rfl⟩
  rw [← hθk] at hA
  -- the eigenvalue of `π k₀` on the homogeneous polynomials of degree `n`
  have hη : (ballLeviDualAction (harrisBallWeightExponents wt) (harrisBallPositiveWeight wt 0)
      (harrisBallNegativeWeight wt)).toFun (ballPhaseMatrix 1 (u : ℂ)) =
        ((u ^ harrisBallNegativeWeight wt : ℂˣ) : ℂ) • 1 :=
    ballLeviDualAction_phase _ _ _ u
  have hdeg (n : ℕ) (φ : Bs) (hφ : φ ∈ ballPolynomialDegree W n) :
      π k₀ φ = ((u ^ (harrisBallNegativeWeight wt + (n : ℤ)) : ℂˣ) : ℂ) • φ := by
    have h := ballPolynomialDegree_eq_eigenspace W
      (ballLeviDualAction (harrisBallWeightExponents wt) (harrisBallPositiveWeight wt 0)
        (harrisBallNegativeWeight wt))
      (isRegular_ballLeviDualAction _ _ _)
      (ballLeviDualSectionWeight_apply _ _ _ (harrisBallWeightBound wt hwt))
      ballUnitaryCompactMatrix ballUnitaryCompactMatrix_mem hu hk₀ hη hpow (Units.ne_zero _) n
    rw [h, Module.End.mem_eigenspace_iff] at hφ
    have hc : ((u ^ (harrisBallNegativeWeight wt + (n : ℤ)) : ℂˣ) : ℂ) =
        ((u ^ harrisBallNegativeWeight wt : ℂˣ) : ℂ) * (u : ℂ) ^ n := by
      rw [zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
    refine hφ.trans ?_
    rw [hc]
  -- the element `θ k₀ * k₀` is the scalar `u`
  have hz : ballUnitaryMatrix (0 + 1) d (θk * (k₀ : HarrisUnitaryGroup 2 I d)) = (u : ℂ) • 1 := by
    rw [hθk]
    change harrisExchangeMatrix * ballUnitaryCompactMatrix k₀ * harrisExchangeMatrix *
      ballUnitaryCompactMatrix k₀ = _
    rw [hk₀, ballPhaseMatrix_one]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [harrisExchangeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hscalar (v : Bs) : π (θk * (k₀ : HarrisUnitaryGroup 2 I d)) v = ((u ^ (∑ j : Fin 2, wt j) : ℂˣ) : ℂ) • v :=
    harrisBallDiscreteSeries_scalar wt hwt (θk * (k₀ : HarrisUnitaryGroup 2 I d)) u hz v
  -- the eigenvalue of `π (θ k₀)` on the homogeneous polynomials of degree `n`
  have hdegθ (n : ℕ) (φ : Bs) (hφ : φ ∈ ballPolynomialDegree W n) :
      π θk φ = ((u ^ (∑ j : Fin 2, wt j) * (u ^ (harrisBallNegativeWeight wt + (n : ℤ)))⁻¹ :
        ℂˣ) : ℂ) • φ := by
    obtain ⟨c, hc⟩ : ∃ c : ℂˣ, c = u ^ (harrisBallNegativeWeight wt + (n : ℤ)) :=
      ⟨_, rfl⟩
    have hinv : π (k₀ : HarrisUnitaryGroup 2 I d)⁻¹ φ = ((c⁻¹ : ℂˣ) : ℂ) • φ := by
      have h1 : φ = ((c⁻¹ : ℂˣ) : ℂ) • π k₀ φ := by
        rw [hdeg n φ hφ, ← hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      calc π (k₀ : HarrisUnitaryGroup 2 I d)⁻¹ φ
          = π (k₀ : HarrisUnitaryGroup 2 I d)⁻¹ (((c⁻¹ : ℂˣ) : ℂ) • π k₀ φ) :=
            congrArg (π (k₀ : HarrisUnitaryGroup 2 I d)⁻¹) h1
        _ = ((c⁻¹ : ℂˣ) : ℂ) • π (k₀ : HarrisUnitaryGroup 2 I d)⁻¹ (π k₀ φ) :=
            map_smul _ _ _
        _ = ((c⁻¹ : ℂˣ) : ℂ) • φ := by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    have hθ : θk = θk * (k₀ : HarrisUnitaryGroup 2 I d) * (k₀ : HarrisUnitaryGroup 2 I d)⁻¹ := by group
    rw [hθ, map_mul, mul_apply_eq_comp, hinv, map_smul, hscalar, smul_smul,
      ← Units.val_mul, mul_comm (c⁻¹), hc]
  -- exponents
  have hexp (n n' : ℕ) :
      (∑ j : Fin 2, wt j) - (harrisBallNegativeWeight wt + n') -
        (harrisBallNegativeWeight wt + n) ≠ 0 := by
    have h01 : wt 1 ≤ wt 0 := hwt (Fin.zero_le _)
    simp only [Fin.sum_univ_two, harrisBallNegativeWeight, Nat.cast_zero]
    omega
  -- density of the homogeneous polynomials
  have hS : Dense (Submodule.span ℂ (⋃ n, (ballPolynomialDegree W n : Set Bs)) : Set Bs) := by
    rw [← Submodule.iSup_eq_span]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (topologicalClosure_iSup_ballPolynomialDegree W)
  have hAv (n : ℕ) (v : Bs) (hv : v ∈ ballPolynomialDegree W n) : A v = 0 := by
    have hθA : π θk (A v) =
        ((u ^ (harrisBallNegativeWeight wt + (n : ℤ)) : ℂˣ) : ℂ) • A v := by
      rw [← mul_apply_eq_comp, ← hA, mul_apply_eq_comp, hdeg n v hv, map_smul]
    have horth : ∀ y ∈ ⋃ n, (ballPolynomialDegree W n : Set Bs), innerSL ℂ (A v) y = 0 := by
      intro y hy
      obtain ⟨n', hy⟩ := Set.mem_iUnion.mp hy
      rw [innerSL_apply_apply]
      have hinner := inner_harrisBallDiscreteSeries (m := 0) wt hwt (d := d) θk (A v) y
      rw [hθA, hdegθ n' y hy] at hinner
      have hsmul := inner_unit_smul_smul
        (u ^ (harrisBallNegativeWeight wt + n))
        (u ^ (∑ j : Fin 2, wt j) * (u ^ (harrisBallNegativeWeight wt + (n' : ℤ)))⁻¹)
        (norm_zpow_unit hu (harrisBallNegativeWeight wt + n)) (A v) y
      have hinner := hsmul.symm.trans hinner
      have hne : ((u ^ (harrisBallNegativeWeight wt + (n : ℤ)))⁻¹ *
          (u ^ (∑ j : Fin 2, wt j) * (u ^ (harrisBallNegativeWeight wt + (n' : ℤ)))⁻¹) :
            ℂˣ) ≠ 1 := by
        intro h1
        apply hexp n n'
        apply zpow_eq_one_iff_of_pow_injective (u := u) hpow
        rw [← h1, zpow_sub, zpow_sub]
        group
      have h2 : (1 - (((u ^ (harrisBallNegativeWeight wt + (n : ℤ)))⁻¹ *
          (u ^ (∑ j : Fin 2, wt j) * (u ^ (harrisBallNegativeWeight wt + (n' : ℤ)))⁻¹) :
            ℂˣ) : ℂ)) * ⟪A v, y⟫_ℂ = 0 := by
        rw [sub_mul, one_mul, hinner, sub_self]
      refine (mul_eq_zero.mp h2).resolve_left fun h3 => hne (Units.ext ?_)
      rw [Units.val_one]
      exact (sub_eq_zero.mp h3).symm
    have hzero : innerSL ℂ (A v) = 0 :=
      ContinuousLinearMap.ext_on hS fun y hy => by rw [horth y hy, zero_apply]
    have := congrArg (fun T => T (A v)) hzero
    simpa [innerSL_apply_apply] using this
  exact ContinuousLinearMap.ext_on hS fun v hv => by
    obtain ⟨n, hv⟩ := Set.mem_iUnion.mp hv
    rw [hAv n v hv, zero_apply]

variable (e : {i : I // i ≠ d} → Fin 2 → ℕ) (c : {i : I // i ≠ d} → ℤ)

/-- With a single place there are no compact-place coordinates, and the compact
factor acts by the identity. -/
theorem harrisCompactPlaceAction_eq_one_of_singlePlace (hplace : ∀ i : I, i = d)
    (g : HarrisUnitaryGroup 2 I d) : harrisCompactPlaceAction e c g = 1 := by
  have hu : harrisCompactPlaceUnits g = 1 :=
    funext fun i => (i.property (hplace i.val)).elim
  rw [harrisCompactPlaceAction_apply, hu, map_one, Units.val_one, mul_one, Units.mul_inv]

local notation "Ts" => HarrisCompactTensorSpace (m := 0) wt hwt e
local notation "T" => harrisCompactTensorDiscreteSeries (m := 0) wt hwt e c

set_option maxHeartbeats 600000 in
/-- The space of bounded intertwiners from the single-place tensor action to its exchange twist. -/
def harrisCompactTensorExchangeIntertwiners (hplace : ∀ i : I, i = d) :
    Submodule ℂ (Ts →L[ℂ] Ts) where
  carrier := {A | ∀ g : HarrisUnitaryGroup 2 I d,
    A.comp (T g) = (T (harrisUnitaryConj (harrisExchangeSimilitude hplace) g)).comp A}
  zero_mem' := fun g =>
    (ContinuousLinearMap.zero_comp (T g)).trans (ContinuousLinearMap.comp_zero _).symm
  add_mem' {A B} hA hB g := by
    change (A + B).comp (T g) =
      (T (harrisUnitaryConj (harrisExchangeSimilitude hplace) g)).comp (A + B)
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    exact congrArg₂ (· + ·) (hA g) (hB g)
  smul_mem' z A hA g := by
    change (z • A).comp (T g) =
      (T (harrisUnitaryConj (harrisExchangeSimilitude hplace) g)).comp (z • A)
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    exact congrArg (fun B : Ts →L[ℂ] Ts => z • B) (hA g)

/-- The single-place tensor action has no nonzero intertwiner with its exchange twist. -/
theorem harrisCompactTensorDiscreteSeries_exchange_rigid (hplace : ∀ i : I, i = d)
    (A : Ts →L[ℂ] Ts)
    (hA : ∀ g : HarrisUnitaryGroup 2 I d,
      A * T g = T (harrisUnitaryConj (harrisExchangeSimilitude hplace) g) * A) : A = 0 := by
  obtain ⟨k₀, hk₀⟩ := exists_harrisBallDiscreteSeries_exchange_rigid wt hwt hplace
  have hT (g : HarrisUnitaryGroup 2 I d) : T g = indexedMatrixTensorOperator 1 (π g) :=
    congrArg (fun M => indexedMatrixTensorOperator M (π g))
      (harrisCompactPlaceAction_eq_one_of_singlePlace e c hplace g)
  have h := hA k₀
  rw [hT k₀, hT (harrisUnitaryConj (harrisExchangeSimilitude hplace) k₀)] at h
  exact eq_zero_of_mul_indexedMatrixTensorOperator_one hk₀ h

theorem harrisCompactTensorExchangeIntertwiners_eq_bot (hplace : ∀ i : I, i = d) :
    harrisCompactTensorExchangeIntertwiners wt hwt e c hplace = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun A hA =>
    harrisCompactTensorDiscreteSeries_exchange_rigid wt hwt e c hplace A hA

end Rigidity

end Langlands.Shimura
