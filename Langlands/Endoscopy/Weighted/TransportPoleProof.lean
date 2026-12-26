import Langlands.Endoscopy.Weighted.TransportPole

/-! # Transport of a pole on the Levi orbit: the proof -/

noncomputable section
open Filter Topology MeasureTheory Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t u v w z

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace TransportPole

section Algebra

variable {F : Type*} [Field F] {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Expansion of a linear map of `κ → F` on the standard basis. -/
lemma linear_apply (τ : (κ → F) ≃ₗ[F] (κ → F)) (v : κ → F) (j : κ) :
    τ v j = ∑ i, v i * τ (fun l => if i = l then 1 else 0) j := by
  have h := congrFun (LinearMap.pi_apply_eq_sum_univ τ.toLinearMap v) j
  simpa only [LinearEquiv.coe_coe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

/-- The polynomial vector transformed by `τ`, using the matrix
coefficients of `τ` as constants. -/
def transform (τ : (κ → F) ≃ₗ[F] (κ → F)) (P : κ → Polynomial (MvPolynomial (Fin n) F))
    (j : κ) : Polynomial (MvPolynomial (Fin n) F) :=
  ∑ i, Polynomial.C (MvPolynomial.C (τ (fun l => if i = l then 1 else 0) j)) * P i

/-- Evaluation of the transformed vector is `τ` applied to the evaluation. -/
lemma eval_transform (τ : (κ → F) ≃ₗ[F] (κ → F)) (P : κ → Polynomial (MvPolynomial (Fin n) F))
    (y : Fin n → F) (t : F) (j : κ) :
    (transform τ P j).eval₂ (MvPolynomial.eval y) t =
      τ (fun i => (P i).eval₂ (MvPolynomial.eval y) t) j := by
  rw [linear_apply, transform, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C, mul_comm]

/-- Evaluation of a coefficient of the transformed vector is `τ` applied to
the evaluated coefficients. -/
lemma coeff_transform (τ : (κ → F) ≃ₗ[F] (κ → F)) (P : κ → Polynomial (MvPolynomial (Fin n) F))
    (m : ℕ) (y : Fin n → F) (j : κ) :
    MvPolynomial.eval y ((transform τ P j).coeff m) =
      τ (fun i => MvPolynomial.eval y ((P i).coeff m)) j := by
  rw [linear_apply, transform, Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul, MvPolynomial.eval_C, mul_comm]

/-- The leading vector of the transformed numerator is the image of the
original leading vector. -/
lemma leading_transform (τ : (κ → F) ≃ₗ[F] (κ → F))
    (P : κ → Polynomial (MvPolynomial (Fin n) F)) (N d : ℕ) (y : Fin n → F) :
    RankOne.leading (transform τ P) N d y = τ (RankOne.leading P N d y) := by
  funext j
  exact coeff_transform τ P (N - d) y j

/-- An invertible linear change keeps the order at the wall, since the
original leading vector has a nonzero evaluation. -/
lemma order_transform [Infinite F] (τ : (κ → F) ≃ₗ[F] (κ → F))
    {P : κ → Polynomial (MvPolynomial (Fin n) F)} {k : ℕ} (hP : RankOne.Order P k k) :
    RankOne.Order (transform τ P) k k := by
  obtain ⟨-, -, j, hj⟩ := hP
  refine ⟨le_rfl, fun _ i hi => absurd hi (by simp), ?_⟩
  rw [Nat.sub_self] at hj ⊢
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y ((P j).coeff 0) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hj (MvPolynomial.funext fun y => by simpa using hc y)
  have hw : (fun i => MvPolynomial.eval y ((P i).coeff 0)) ≠ 0 := fun h => hy (congrFun h j)
  have hτw : τ (fun i => MvPolynomial.eval y ((P i).coeff 0)) ≠ 0 := by
    rwa [Ne, LinearEquiv.map_eq_zero_iff]
  obtain ⟨j', hj'⟩ := Function.ne_iff.mp hτw
  refine ⟨j', fun h0 => hj' ?_⟩
  rw [← coeff_transform, h0, map_zero, Pi.zero_apply]

end Algebra

section Continuity

variable {F : Type*} [NontriviallyNormedField F] {n : ℕ}

/-- At a fixed parameter, a polynomial with polynomial coefficients is
continuous in the coordinate. -/
lemma continuous_eval₂ (Q : Polynomial (MvPolynomial (Fin n) F)) (t : F) :
    Continuous fun y : Fin n → F => Q.eval₂ (MvPolynomial.eval y) t := by
  simp_rw [Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ => (MvPolynomial.continuous_eval _).mul continuous_const

end Continuity

section Measurability

variable {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Measurability of a measurably varying linear map applied to a
measurable vector, by the finite linear expansion. -/
lemma measurable_apply {Z : Type*} [MeasurableSpace Z] (τ : Z → (κ → F) ≃ₗ[F] (κ → F))
    (hτ : ∀ v, Measurable fun x => τ x v) {w : Z → κ → F} (hw : Measurable w) :
    Measurable fun x => τ x (w x) := by
  refine Measurable.of_eval fun j => ?_
  have h : (fun x => τ x (w x) j) =
      fun x => ∑ i, w x i * τ x (fun l => if i = l then 1 else 0) j :=
    funext fun x => linear_apply (τ x) (w x) j
  rw [h]
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hw).mul ((measurable_pi_apply j).comp (hτ _))

end Measurability

end TransportPole

open TransportPole in
/-- A pole of order `k` at a fixed representative, transported by the
coordinates and linear maps of `ParabolicMotion.WallCoordinates`, gives
`ParabolicMotion.WallRatio` with the exponent `d = k * s`. -/
theorem transportPole : TransportPoleStatement.{t,u,v,w,z} := by
  intro G _ _ _ _ _ X _ M _ _ _ _ _ Y _ B C A H F _ _ _ _ I _ S δ N χ hχ hχ1 n κ _ Δ f k d s h
    hPole hd hW
  classical
  obtain ⟨u, P, hu, hP, hPeq⟩ := hPole
  obtain ⟨η, hη, hη0, y, τ, hy, hτ, hqmp, hev⟩ := hW
  have ht : Tendsto (fun b => χ b - 1) (𝓝[positions F S] 1) (𝓝 0) := by
    simpa using hχ.sub_const 1
  have hut : Tendsto (fun b => u.eval (χ b - 1)) (𝓝[positions F S] 1) (𝓝 (u.eval 0)) :=
    (u.continuous.tendsto 0).comp ht
  have hden : ∀ᶠ b in 𝓝[positions F S] 1, (χ b - 1) ^ k * u.eval (χ b - 1) ≠ 0 := by
    filter_upwards [hχ1, hut.eventually_ne hu] with b h1 h2
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h1)) h2
  have hτ' : ∀ v, Measurable fun p : LeftQuotient A × N.D.P.U => τ p.1 v :=
    fun v => (hτ v).comp measurable_fst
  let wv : Torus F I → LeftQuotient A × N.D.P.U → κ → F := fun b p =>
    τ p.1 (fun i => (P i).eval₂ (MvPolynomial.eval (y p.1 p.2)) (χ b - 1))
  let vv : Torus F I → LeftQuotient A × N.D.P.U → κ → F := fun b p =>
    ((χ b - 1) ^ k * u.eval (χ b - 1))⁻¹ • wv b p
  have hwv : ∀ b, Measurable (wv b) := fun b =>
    measurable_apply (fun p : LeftQuotient A × N.D.P.U => τ p.1) hτ'
      (Measurable.of_eval fun i => (continuous_eval₂ (P i) (χ b - 1)).measurable.comp hy)
  unfold ParabolicMotion.WallRatio
  refine ⟨fun b p => ‖(χ b - (χ b)⁻¹) ^ k • vv b p‖ ^ s, k, s, ?_, hd, ?_, ?_⟩
  · intro b
    have h1 : Measurable fun p : LeftQuotient A × N.D.P.U => vv b p :=
      (hwv b).const_smul ((χ b - 1) ^ k * u.eval (χ b - 1))⁻¹
    have h2 : Measurable fun p : LeftQuotient A × N.D.P.U =>
        (χ b - (χ b)⁻¹) ^ k • vv b p := h1.const_smul ((χ b - (χ b)⁻¹) ^ k)
    exact h2.norm.pow_const s
  · unfold RankOne.PolynomialRatio
    refine ⟨κ, inferInstance, n, k, η, hη, hη0, y, fun x => transform (τ x) P, ?_, ?_, ?_⟩
    · filter_upwards [hqmp] with x hx
      exact ⟨hx, order_transform _ hP⟩
    · have hm : Measurable fun p : LeftQuotient A × N.D.P.U =>
          RankOne.leading (transform (τ p.1) P) k k (y p.1 p.2) := by
        simp only [leading_transform]
        exact measurable_apply (fun p : LeftQuotient A × N.D.P.U => τ p.1) hτ'
          (Measurable.of_eval fun i =>
            (MvPolynomial.continuous_eval ((P i).coeff (k - k))).measurable.comp hy)
      exact hm (measurableSet_singleton 0).compl
    · refine Filter.Eventually.of_forall fun p =>
        ⟨fun b => u.eval (χ b - 1), u.eval 0, fun b => vv b p, hut, hu, ?_⟩
      filter_upwards [hden] with b hb
      refine ⟨fun j => ?_, rfl⟩
      simp only [vv, wv, Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hb, eval_transform]
  · filter_upwards [hev, hden] with b hb hb'
    filter_upwards [hb] with x hx
    obtain ⟨h1, h2⟩ := hx
    dsimp only [vv, wv]
    rw [h1, h2]
    have hpole : (fun i => (P i).eval₂ (MvPolynomial.eval (Δ (χ b - 1) (y x.1 x.2.1))) (χ b - 1))
        = ((χ b - 1) ^ k * u.eval (χ b - 1)) • f (y x.1 x.2.1) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hPeq]
    rw [hpole, map_smul, inv_smul_smul₀ hb', norm_smul, norm_pow,
      Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_natCast _ d, hd,
      Real.rpow_mul (norm_nonneg _), Real.rpow_natCast]

end Langlands.Endoscopy.Weighted.Unramified
