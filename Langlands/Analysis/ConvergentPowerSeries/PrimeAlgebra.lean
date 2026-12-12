import Langlands.MathlibBase
import Langlands.CommutativeAlgebra.SeparableNoetherNormalization

/-!
# Algebraic input for the prime case

Let `R → A` be an injective integral extension of domains over `ℂ`, with `A` generated over `ℂ`
by `b : Fin N → A`. For all but finitely many `t : ℂ`, the element `∑ j, t ^ j • b j` generates
the fraction field of `A` over that of `R`. A primitive element bounds the denominators of the
elements of `A`, and its minimal polynomial divides every polynomial vanishing at it.
-/

open scoped IntermediateField nonZeroDivisors

namespace Langlands.Analysis.ConvergentPowerSeries

section Roots

/-- A nonzero vector `a` gives a nonzero polynomial `∑ j, a j X ^ j`, so only finitely many
`t` satisfy `∑ j, κ t ^ j * a j = 0`. -/
theorem finite_setOf_sum_pow_mul_eq_zero {F : Type*} [Field F] (κ : ℂ →+* F) {N : ℕ}
    {a : Fin N → F} (ha : a ≠ 0) :
    {t : ℂ | ∑ j : Fin N, κ t ^ (j : ℕ) * a j = 0}.Finite := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
  set p : Polynomial F := ∑ j : Fin N, Polynomial.C (a j) * Polynomial.X ^ (j : ℕ) with hp
  have hcoeff : p.coeff j₀ = a j₀ := by
    rw [hp, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right (fun h => hj (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ j₀) h), ite_eq_left rfl]
  have hp0 : p ≠ 0 := fun h => hj₀ (by rw [← hcoeff, h, Polynomial.coeff_zero]; rfl)
  refine ((Polynomial.finite_setOfPred_isRoot hp0).preimage κ.injective.injOn).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot.def, hp,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [← ht]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Roots

section Generic

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [Algebra R A]
  [Algebra ℂ R] [Algebra ℂ A] [IsScalarTower ℂ R A]

attribute [local instance] FractionRing.liftAlgebra

omit [IsDomain R] in
/-- Two homomorphisms from the fraction field of `A` agreeing on `R` and on generators of `A`
over `ℂ` are equal. -/
theorem algHom_ext_of_generators {N : ℕ} {b : Fin N → A}
    (hb : Algebra.adjoin ℂ (Set.range b) = ⊤) [FaithfulSMul R (FractionRing A)]
    {Ω : Type*} [Field Ω] [Algebra (FractionRing R) Ω]
    {φ ψ : FractionRing A →ₐ[FractionRing R] Ω}
    (h : ∀ j, φ (algebraMap A (FractionRing A) (b j)) = ψ (algebraMap A (FractionRing A) (b j))) :
    φ = ψ := by
  have hC : ∀ c : ℂ, φ (algebraMap A (FractionRing A) (algebraMap ℂ A c)) =
      ψ (algebraMap A (FractionRing A) (algebraMap ℂ A c)) := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ R A, ← IsScalarTower.algebraMap_apply R A,
      IsScalarTower.algebraMap_apply R (FractionRing R), φ.commutes, ψ.commutes]
  have hA : ∀ a : A, φ (algebraMap A (FractionRing A) a) = ψ (algebraMap A (FractionRing A) a) := by
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (Set.range b) := hb ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
    | algebraMap c => exact hC c
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, map_mul, hx, hy]
  have hring : (φ : FractionRing A →+* Ω) = ψ := IsLocalization.ringHom_ext A⁰
    (RingHom.ext fun a => hA a)
  exact AlgHom.toRingHom_injective hring

variable [Module.IsTorsionFree R A] [Module.Finite R A]

instance : FaithfulSMul R (FractionRing A) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R A (FractionRing A)]
  exact (IsFractionRing.injective A (FractionRing A)).comp
    (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance)

/-- For all but finitely many `t : ℂ`, the element `∑ j, t ^ j • b j` is a primitive element of
the fraction field of `A` over the fraction field of `R`. -/
theorem finite_setOf_not_primitive {N : ℕ} (b : Fin N → A)
    (hb : Algebra.adjoin ℂ (Set.range b) = ⊤) :
    {t : ℂ | (FractionRing R)⟮algebraMap A (FractionRing A) (∑ j : Fin N, t ^ (j : ℕ) • b j)⟯ ≠ ⊤}.Finite := by
  classical
  set K := FractionRing R
  set L := FractionRing A
  have : CharZero K := charZero_of_injective_algebraMap
    ((algebraMap R K).comp (algebraMap ℂ R)).injective
  set Ω := AlgebraicClosure L
  have hsplit : ∀ x : L, ((minpoly K x).map (algebraMap K Ω)).Splits := fun x =>
    IsAlgClosed.splits _
  set κ : ℂ →+* Ω := (algebraMap K Ω).comp ((algebraMap R K).comp (algebraMap ℂ R))
  have hval : ∀ (φ : L →ₐ[K] Ω) (t : ℂ), φ (algebraMap A L (∑ j : Fin N, t ^ (j : ℕ) • b j)) =
      ∑ j : Fin N, κ t ^ (j : ℕ) * φ (algebraMap A L (b j)) := fun φ t => by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ R A, map_mul, map_mul,
      ← IsScalarTower.algebraMap_apply R A L, IsScalarTower.algebraMap_apply R K L, φ.commutes]
    simp [κ, map_pow]
  have hfin : (⋃ (φ : L →ₐ[K] Ω) (ψ : L →ₐ[K] Ω) (_ : φ ≠ ψ),
      {t : ℂ | ∑ j : Fin N, κ t ^ (j : ℕ) *
        (φ (algebraMap A L (b j)) - ψ (algebraMap A L (b j))) = 0}).Finite := by
    refine Set.finite_iUnion fun φ => Set.finite_iUnion fun ψ => Set.finite_iUnion fun hφψ => ?_
    refine finite_setOf_sum_pow_mul_eq_zero κ fun h0 => hφψ (algHom_ext_of_generators hb ?_)
    intro j
    exact sub_eq_zero.mp (congrFun h0 j)
  refine hfin.subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq] at ht
  replace ht := mt (Field.primitive_element_iff_algHom_eq_of_eval' K Ω hsplit _).mpr ht
  obtain ⟨φ, ψ, hφψ, hne⟩ : ∃ φ ψ : L →ₐ[K] Ω, φ (algebraMap A L (∑ j : Fin N, t ^ (j : ℕ) • b j)) =
      ψ (algebraMap A L (∑ j : Fin N, t ^ (j : ℕ) • b j)) ∧ φ ≠ ψ := by
    by_contra hcon
    push Not at hcon
    exact ht fun φ ψ h => hcon φ ψ h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨φ, ψ, hne, ?_⟩
  rw [hval, hval] at hφψ
  simp only [mul_sub, Finset.sum_sub_distrib, hφψ, sub_self]

omit [Algebra ℂ R] [Algebra ℂ A] [IsScalarTower ℂ R A] in
/-- Elements of `A` have bounded denominators with respect to a primitive element. -/
theorem exists_mul_eq_aeval {u : A}
    (hu : (FractionRing R)⟮algebraMap A (FractionRing A) u⟯ = ⊤) (a : A) :
    ∃ r : R, r ≠ 0 ∧ ∃ q : Polynomial R, algebraMap R A r * a = Polynomial.aeval u q := by
  classical
  set K := FractionRing R
  set L := FractionRing A
  have hint : IsIntegral K (algebraMap A L u) := IsIntegral.of_finite K _
  have ha : algebraMap A L a ∈ Algebra.adjoin K {algebraMap A L u} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hu]
    exact Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨p, hp⟩ := ha
  obtain ⟨r, hr, hrp⟩ := IsLocalization.integerNormalization_spec R⁰ p
  refine ⟨r, nonZeroDivisors.ne_zero hr, IsLocalization.integerNormalization R⁰ p, ?_⟩
  apply IsFractionRing.injective A L
  have h1 := congrArg (Polynomial.aeval (algebraMap A L u)) hrp
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply] at h1
  rw [h1, map_mul, AlgHom.map_smul_of_tower]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
  rw [hp, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

end Generic

end Langlands.Analysis.ConvergentPowerSeries
