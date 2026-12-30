import Langlands.Stabilization.Local.Archimedean.RationalWeightedCharacter

/-! # Factorization of the weighted operator and its trace family

We prove the identity following (2) in Mœglin–Waldspurger IX.5.4 with the normalizations
of IX.5.1–2. The two consequences concern scalar families, with the trace taken before
forming the coefficient.
-/

open Filter
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.OutsideSplitting

namespace Langlands.Stabilization.Local.Archimedean

universe u v w

namespace IntertwiningFamily

/-- A nonzero scalar passes through `Ring.inverse` as its reciprocal, even for a nonunit `x`. -/
theorem ringInverse_smul {A : Type w} [Ring A] [Algebra ℂ A] {c : ℂ} (hc : c ≠ 0) (x : A) :
    Ring.inverse (c • x) = c⁻¹ • Ring.inverse x := by
  have hu : IsUnit (algebraMap ℂ A c) := (isUnit_iff_ne_zero.mpr hc).map _
  have hinv : Ring.inverse (algebraMap ℂ A c) = algebraMap ℂ A c⁻¹ := by
    have := (Ring.inverse_mul_eq_iff_eq_mul (algebraMap ℂ A c) 1 (algebraMap ℂ A c⁻¹) hu).mpr
      (by rw [← map_mul, mul_inv_cancel₀ hc, map_one])
    simpa using this
  rw [Algebra.smul_def, Ring.inverse_mul (Or.inl hu), hinv, Algebra.smul_def,
    Algebra.commutes]

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : Submodule ℝ E}
  {V : Type u} [AddCommGroup V] [Module ℂ V] {A : Type w} [Ring A] [Algebra ℂ A]

/-- The change of both normalizing factors in `μ` uses only the scalar inverse laws. -/
theorem muRat_eq (F : IntertwiningFamily a V A) (P' : Finset E) (l : V) :
    F.muRat P' l = (F.backward P').rho l * (F.forward P').rho l * F.mu P' l := by
  simp only [muRat, NormalizationData.rationalFactor, mu, mul_inv, inv_inv]
  ac_rfl

/-- MW IX.5.4, the operator identity immediately following (2). -/
theorem operator_eq (F : IntertwiningFamily a V A) (P' : Finset E) (l : V) (Λ : StrongDual ℝ a)
    (h : F.RhoNonvanishing P' l Λ) :
    F.operator P' l Λ = F.rhoFamily P' l Λ • F.ratOperator P' l Λ := by
  obtain ⟨hb, hbm, hf, hfm, hfe⟩ := h
  unfold operator ratOperator ratJ NormalizationData.partialNormalization rhoFamily
  rw [muRat_eq, muRat_eq, ringInverse_smul (inv_ne_zero hf), smul_mul_smul_comm,
    smul_smul, smul_smul]
  congr 1
  generalize l + (2⁻¹ : ℂ) • F.imag Λ = m at hbm hfm ⊢
  simp only [mul_inv, inv_inv]
  field_simp

/-- Nonvanishing of the four factors in (2) gives a nonzero scalar on each chamber. -/
theorem rhoFamily_ne_zero (F : IntertwiningFamily a V A) {P' : Finset E} {l : V}
    {Λ : StrongDual ℝ a} (h : F.RhoNonvanishing P' l Λ) : F.rhoFamily P' l Λ ≠ 0 := by
  obtain ⟨hb, hbm, _, hfm, hfe⟩ := h
  unfold rhoFamily
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb (inv_ne_zero hbm)) (inv_ne_zero hfm)) hfe

/-- Right multiplication by `I` and application of `tr` preserve the scalar factor. -/
theorem traceFamily_eq (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ) (I : A) {P' : Finset E}
    {l : V} {Λ : StrongDual ℝ a} (h : F.RhoNonvanishing P' l Λ) :
    F.traceFamily tr I l P' Λ = F.rhoFamily P' l Λ * F.ratTraceFamily tr I l P' Λ := by
  unfold traceFamily ratTraceFamily
  rw [operator_eq F P' l Λ h, smul_mul_assoc, map_smul, smul_eq_mul]

/-- Eventual nonvanishing suffices for equality of the two coefficients. -/
theorem weightedCharacter_eq [FiniteDimensional ℝ E] (R : Finset E)
    (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V)
    (h : ∀ P' ∈ parabolics R a, ∀ᶠ x in approach R a, F.RhoNonvanishing P' l (innerSL ℝ x)) :
    F.weightedCharacter R tr I l =
      coefficient R a (familyMul a (fun P' Λ => F.rhoFamily P' l Λ) (F.ratTraceFamily tr I l)) := by
  unfold weightedCharacter coefficient
  have hall : ∀ᶠ x in approach R a, ∀ P' ∈ parabolics R a,
      F.RhoNonvanishing P' l (innerSL ℝ x) := (Filter.eventually_all_finset _).2 h
  unfold limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [hall] with x hx
  unfold cM
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [traceFamily_eq F tr I (hx S hS)]
  rfl

/-- Pointwise division by the nowhere vanishing scalar family preserves smoothness
and agreement on the common walls of adjacent chambers. -/
theorem isFamily_ratTraceFamily [FiniteDimensional ℝ E] (R : Finset E)
    (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V)
    (h : ∀ P' ∈ parabolics R a, ∀ Λ : StrongDual ℝ a, F.RhoNonvanishing P' l Λ)
    (hc : IsFamily R a (F.traceFamily tr I l))
    (hd : IsFamily R a (fun P' Λ => F.rhoFamily P' l Λ)) :
    IsFamily R a (F.ratTraceFamily tr I l) := by
  have key : ∀ S ∈ parabolics R a, F.ratTraceFamily tr I l S =
      fun Λ => F.traceFamily tr I l S Λ * (F.rhoFamily S l Λ)⁻¹ := by
    intro S hS
    funext Λ
    rw [traceFamily_eq F tr I (h S hS Λ), mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (rhoFamily_ne_zero F (h S hS Λ)), one_mul]
  refine ⟨fun S hS => ?_, fun S hS S' hS' v hv Λ hΛ => ?_⟩
  · rw [key S hS]
    exact (hc.1 S hS).mul ((hd.1 S hS).inv fun Λ => rhoFamily_ne_zero F (h S hS Λ))
  · rw [key S hS, key S' hS']
    exact congrArg₂ (· * ·) (hc.2 S hS S' hS' v hv Λ hΛ)
      (congrArg Inv.inv (hd.2 S hS S' hS' v hv Λ hΛ))

/-- The factorization and its two scalar consequences for rational weighted characters. -/
theorem rationalWeightedCharacter_statement : RationalWeightedCharacterStatement.{u, v, w} := by
  refine ⟨fun F P' l Λ h => operator_eq F P' l Λ h, ?_, ?_⟩
  · intro E _ _ _ R a V _ _ A _ _ F tr I l h
    exact weightedCharacter_eq R F tr I l h
  · intro E _ _ _ R a V _ _ A _ _ F tr I l h hc hd
    exact isFamily_ratTraceFamily R F tr I l h hc hd

end IntertwiningFamily

end Langlands.Stabilization.Local.Archimedean
