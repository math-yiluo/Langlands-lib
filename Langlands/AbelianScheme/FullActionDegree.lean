import Langlands.AbelianVariety.FiniteField.EndomorphismCharacteristicPolynomial
import Langlands.AbelianVariety.FiniteField.RationalTateInjective
import Langlands.AbelianVariety.FiniteField.TateSplitSurjectivity
import Langlands.AbelianVariety.FiniteField.FrobeniusTateWeilPolynomial
import Langlands.LinearAlgebra.MonogenicEmbeddingConjugacy
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Degrees for a full action of a ring of integers -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct nonZeroDivisors

namespace Langlands.AbelianScheme.FrobeniusLieRank

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

variable {L : Type} [Field L] [NumberField L]

private theorem rationalize {D : Type*} [Ring D] [Algebra ℚ D] (φ : 𝓞 L →+* D) :
    ∃ ρ : L →ₐ[ℚ] D, ∀ a : 𝓞 L, ρ a = φ a := by
  let := (Algebra.isPushout_of_isLocalization ℤ⁰ ℚ (𝓞 L) L).symm
  let e := Algebra.IsPushout.equiv ℤ ℚ (𝓞 L) L
  let f : 𝓞 L →ₐ[ℤ] D := { φ with commutes' := fun i => by simp }
  let F := AlgHom.liftEquiv ℤ ℚ (𝓞 L) D f
  refine ⟨F.comp e.symm.toAlgHom, fun a => ?_⟩
  have he : e (1 ⊗ₜ[ℤ] a) = (a : L) := by simp [e, Algebra.IsPushout.equiv_tmul]
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← he, AlgEquiv.symm_apply_apply]
  change (1 : ℚ) • φ a = φ a
  rw [one_smul]

private theorem det_full {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (φ : K ⊗[ℚ] L →ₐ[K] Module.End K V) (hinj : Function.Injective φ)
    (hrank : Module.finrank K V = Module.finrank ℚ L) (x : L) :
    LinearMap.det (φ (1 ⊗ₜ[ℚ] x)) = algebraMap ℚ K (Algebra.norm ℚ x) := by
  let b := Module.finBasisOfFinrankEq K V hrank
  let c := Module.finBasisOfFinrankEq K (K ⊗[ℚ] L) Module.finrank_baseChange
  let ψ := Algebra.lmul K (K ⊗[ℚ] L)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ L
  have ht : Algebra.adjoin ℚ {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral θ).isAlgebraic, hθ, IntermediateField.top_toSubalgebra]
  obtain ⟨g, hg⟩ := Langlands.exists_conj_of_adjoin_eq_top ht rfl
    ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp φ)
    ((LinearMap.toMatrixAlgEquiv c).toAlgHom.comp ψ)
    ((LinearMap.toMatrixAlgEquiv b).injective.comp hinj)
    ((LinearMap.toMatrixAlgEquiv c).injective.comp Algebra.lmul_injective)
  have h := congrArg Matrix.det (hg (1 ⊗ₜ[ℚ] x))
  simp only [Matrix.det_mul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h
  erw [LinearMap.det_toMatrix b, LinearMap.det_toMatrix c] at h
  have he : ψ (1 ⊗ₜ[ℚ] x) = (Algebra.lmul ℚ L x).baseChange K := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r y
    simp [ψ, Algebra.TensorProduct.tmul_mul_tmul]
  rw [he, LinearMap.det_baseChange] at h
  rw [← Algebra.norm_apply] at h
  rw [← h, mul_right_comm, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]

open Tate.PrimeAdic EndomorphismEulerDegree

variable {k : Type} [Field k] {A : AbelianScheme (Spec (.of k))} {g : ℕ}

private theorem tate_inj (A : AbelianScheme (Spec (.of k))) {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) : Function.Injective (extendRationalTateEndAction A ℓ) := by
  let E : End0 A ≃ₗ[ℚ] Hom0 A A := CategoryTheory.End.linearEquiv
  let F := E.baseChange ℚ ℚ_[ℓ] _ _
  let T := Scheme.specAlgebraicClosure k
  have he : (extendRationalTateEndAction A ℓ).toLinearMap =
      (extendRationalTateHomMapAt A A ℓ T).comp F.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c f
    rfl
  change Function.Injective (extendRationalTateEndAction A ℓ).toLinearMap
  rw [he]
  intro x y heq
  apply F.injective
  exact extendRationalTateHomMapAt_injective A A ℓ hℓ heq

private theorem full_action (α : 𝓞 L →+* End A) (hn : 2 * g = Module.finrank ℚ L)
    (hg : A.HasRelativeDimension g) :
    ∃ ρ : L →ₐ[ℚ] End0 A, Function.Injective ρ ∧
      (∀ a : 𝓞 L, ρ a = endToEnd0 A (α a)) ∧
      ∀ a : 𝓞 L, endomorphismEulerDegree A g (α a).asHom = (Algebra.norm ℤ a : ℚ) := by
  have hex : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
    by_cases h₂ : (2 : k) = 0
    · refine ⟨3, Nat.prime_three, ?_⟩
      rw [show ((3 : ℕ) : k) = (2 : k) + 1 by norm_num, h₂, zero_add]
      exact one_ne_zero
    · exact ⟨2, Nat.prime_two, by simpa using h₂⟩
  obtain ⟨ℓ, hℓp, hℓ⟩ := hex
  have : Fact ℓ.Prime := ⟨hℓp⟩
  let T := Scheme.specAlgebraicClosure k
  have hu : IsUnit (ℓ : Γ(Spec (.of k), ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  obtain ⟨hfin, hr⟩ := (geometricPrimeAdicRank _ A g hg ℓ hu (AlgebraicClosure k) T.hom).2
  have hr' : Module.finrank ℚ_[ℓ] (Rational A T ℓ) = Module.finrank ℚ L := hr.trans hn
  have : Nontrivial (Rational A T ℓ) := Module.nontrivial_of_finrank_pos
    (hr'.symm ▸ Module.finrank_pos (R := ℚ) (M := L))
  have : Nontrivial (End0 A) := (rationalEndAction T ℓ A).toRingHom.domain_nontrivial
  obtain ⟨ρ, hρ⟩ := rationalize ((endToEnd0 A).comp α)
  refine ⟨ρ, ρ.injective, hρ, fun a => ?_⟩
  let ψ := Algebra.TensorProduct.map (AlgHom.id ℚ_[ℓ] ℚ_[ℓ]) ρ
  have hi : Function.Injective ψ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) ρ.toLinearMap ρ.injective
  have : Module.Finite ℚ_[ℓ] (Rational A (Scheme.specAlgebraicClosure k) ℓ) := hfin
  have hd := det_full ((extendRationalTateEndAction A ℓ).comp ψ)
    ((tate_inj A hℓ).comp hi) hr' (a : L)
  rw [AlgHom.comp_apply, show ψ (1 ⊗ₜ[ℚ] (a : L)) = 1 ⊗ₜ[ℚ] ρ a from rfl, hρ,
    extendRationalTateEndAction_tmul, one_smul, ← Algebra.coe_norm_int] at hd
  apply (algebraMap ℚ ℚ_[ℓ]).injective
  rw [← hd]
  change (endomorphismEulerDegree A g (α a).asHom : ℚ_[ℓ]) =
    LinearMap.det (rationalTateIntegralEndAction ℓ (α a))
  rw [rationalTateIntegralEndAction_apply, endomorphismEulerDegree_eq_tateDet hg hℓ]

/-- A nonzero integer acting in full degree is an isogeny of the norm degree. -/
theorem full_action_degree (α : 𝓞 L →+* End A) (hn : 2 * g = Module.finrank ℚ L)
    (hg : A.HasRelativeDimension g) {a : 𝓞 L} (ha : a ≠ 0) :
    IsIsogeny (α a).asHom ∧ ∀ y : A.X.left,
      (hom (α a).asHom).finrank y = Ideal.absNorm (Ideal.span {a}) := by
  obtain ⟨_, _, _, h⟩ := full_action α hn hg
  have hi : IsIsogeny (α a).asHom := by
    by_contra hf
    have hz := endomorphismEulerDegree_eq_zero_of_not_isogeny hg _ hf
    rw [h, Int.cast_eq_zero] at hz
    exact (Algebra.norm_ne_zero_iff.mpr ha) hz
  refine ⟨hi, fun y => ?_⟩
  have he := h a
  rw [endomorphismEulerDegree_isogeny hg _ hi y] at he
  have he' : ((hom (α a).asHom).finrank y : ℤ) = Algebra.norm ℤ a := by exact_mod_cast he
  rw [Ideal.absNorm_span_singleton, ← he', Int.natAbs_natCast]

open Cohomology.Weights Polynomial

/-- The absolute norm of an integer acting as Frobenius is `q^g`. -/
theorem frobenius_norm [Finite k] (α : 𝓞 L →+* End A) (hn : 2 * g = Module.finrank ℚ L)
    (hg : A.HasRelativeDimension g) {π : 𝓞 L} (hπ : α π = fieldFrobenius A) :
    Ideal.absNorm (Ideal.span {π}) = Nat.card k ^ g := by
  obtain ⟨ρ, hi, hρ, _⟩ := full_action α hn hg
  have hm : frobeniusMinimalPolynomial A = minpoly ℚ (π : L) := by
    unfold frobeniusMinimalPolynomial
    rw [← minpoly.algHom_eq (frobeniusAlgebraInclusion A)
      (frobeniusAlgebraInclusion_injective A), frobeniusAlgebraInclusion_generator,
      ← hπ, ← hρ, minpoly.algHom_eq ρ hi]
  have hw (σ : L →ₐ[ℚ] ℂ) : ‖σ π‖ = Real.sqrt (Nat.card k) := by
    have hz : aeval (σ π) (frobeniusMinimalPolynomial A) = 0 := by
      rw [hm, aeval_algHom_apply, minpoly.aeval, map_zero]
    simpa only [HasComplexWeight, radius, Int.cast_one, Real.sqrt_eq_rpow] using
      (isWeilNumber_of_aeval_frobeniusMinimalPolynomial A _ hz).hasComplexWeight
  have hd := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (π : L))
  rw [← Algebra.coe_norm_int, map_intCast, ← norm_natAbs, Complex.norm_natCast,
    norm_prod] at hd
  simp only [hw, Finset.prod_const, Finset.card_univ, AlgHom.card, ← hn, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg _)] at hd
  rw [Ideal.absNorm_span_singleton]
  exact_mod_cast hd

end Langlands.AbelianScheme.FrobeniusLieRank
