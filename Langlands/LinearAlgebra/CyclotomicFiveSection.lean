import Langlands.MathlibBase

/-! # Equivariant sections over `ℤ[ζ₅]`

An abelian group with an endomorphism `σ` satisfying `1 + σ + σ² + σ³ + σ⁴ = 0` is a module
over `ℤ[X]/(Φ₅) ≅ ℤ[ζ₅]`, a principal ideal domain. This module proves
`SumPowFiveSectionStatement`: a surjective additive map between two such groups that
intertwines the endomorphisms, with finitely generated torsion-free target, has an
intertwining additive section.
-/

open Polynomial NumberField

namespace Langlands.LinearAlgebra

universe u

/-- The minimal polynomial over `ℤ` of the generator of the integral power basis. -/
theorem cyclotomicFive_minpoly (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {5} ℚ K] :
    minpoly ℤ (IsCyclotomicExtension.zeta_spec 5 ℚ K).integralPowerBasis.gen =
      cyclotomic 5 ℤ := by
  rw [IsPrimitiveRoot.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
  exact (cyclotomic_eq_minpoly (IsCyclotomicExtension.zeta_spec 5 ℚ K) (by norm_num)).symm

/-- Evaluating the fifth cyclotomic polynomial at an element gives the sum of its first five
powers. -/
theorem aeval_cyclotomic_five {A : Type*} [Ring A] (σ : A) :
    aeval σ (cyclotomic 5 ℤ) = ∑ i ∈ Finset.range 5, σ ^ i := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [cyclotomic_prime, map_sum]
  simp

/-- Additive maps intertwining two endomorphisms intertwine every polynomial in them. -/
theorem comp_aeval_eq_of_comp_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {σM : M →ₗ[ℤ] M} {σN : N →ₗ[ℤ] N} {φ : M →ₗ[ℤ] N} (hφ : φ ∘ₗ σM = σN ∘ₗ φ)
    (p : ℤ[X]) : φ ∘ₗ aeval σM p = aeval σN p ∘ₗ φ := by
  have hpow : ∀ n : ℕ, φ ∘ₗ (σM ^ n) = (σN ^ n) ∘ₗ φ := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id,
        LinearMap.comp_id, LinearMap.id_comp]
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hφ, LinearMap.comp_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
      LinearMap.comp_smul, LinearMap.smul_comp, hpow]

/-- Auxiliary form of `exists_section_of_sum_pow_five_eq_zero` for a chosen fifth cyclotomic
field. -/
private theorem exists_section_of_sum_pow_five_eq_zero_aux (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] [Module.IsTorsionFree ℤ N]
    (σM : M →ₗ[ℤ] M) (σN : N →ₗ[ℤ] N)
    (hM : ∑ i ∈ Finset.range 5, σM ^ i = 0) (hN : ∑ i ∈ Finset.range 5, σN ^ i = 0)
    (φ : M →ₗ[ℤ] N) (hφ : φ ∘ₗ σM = σN ∘ₗ φ) (hs : Function.Surjective φ) :
    ∃ ψ : N →ₗ[ℤ] M, ψ ∘ₗ σN = σM ∘ₗ ψ ∧ φ ∘ₗ ψ = LinearMap.id := by
  have hζ := IsCyclotomicExtension.zeta_spec 5 ℚ K
  let pb := hζ.integralPowerBasis
  have hmin := cyclotomicFive_minpoly K
  let ρM : 𝓞 K →ₐ[ℤ] Module.End ℤ M :=
    pb.lift σM (by rw [hmin, aeval_cyclotomic_five, hM])
  let ρN : 𝓞 K →ₐ[ℤ] Module.End ℤ N :=
    pb.lift σN (by rw [hmin, aeval_cyclotomic_five, hN])
  let : Module (𝓞 K) M := Module.compHom M ρM.toRingHom
  let : Module (𝓞 K) N := Module.compHom N ρN.toRingHom
  have hsmulM : ∀ (r : 𝓞 K) (x : M), r • x = ρM r x := fun _ _ => rfl
  have hsmulN : ∀ (r : 𝓞 K) (y : N), r • y = ρN r y := fun _ _ => rfl
  have hintN : ∀ (n : ℤ) (y : N), (algebraMap ℤ (𝓞 K) n) • y = n • y := by
    intro n y
    rw [hsmulN, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply]
  have hρ : ∀ (r : 𝓞 K) (x : M), φ (ρM r x) = ρN r (φ x) := by
    intro r x
    obtain ⟨p, rfl⟩ := pb.exists_eq_aeval' r
    rw [pb.lift_aeval, pb.lift_aeval]
    exact LinearMap.congr_fun (comp_aeval_eq_of_comp_eq hφ p) x
  let φ' : M →ₗ[𝓞 K] N :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun r x => hρ r x }
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.five_pid K
  have : Module.Finite (𝓞 K) N := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) N
  have : Module.IsTorsionFree (𝓞 K) N := by
    refine (Module.isTorsionFree_iff_smul_eq_zero).2 fun r y hry => ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    right
    have hne := Ideal.under_ne_bot_of_algebraic_mem (R := ℤ) hr (Ideal.mem_span_singleton_self r)
      (RingOfIntegers.isIntegral r).isAlgebraic
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hm)
    have hmy : m • y = 0 := by
      rw [← hintN, ← hc, mul_smul, hry, smul_zero]
    exact (smul_eq_zero.1 hmy).resolve_left hm0
  obtain ⟨ψ', hψ'⟩ := Module.projective_lifting_property φ' LinearMap.id hs
  refine ⟨ψ'.restrictScalars ℤ, ?_, ?_⟩
  · ext y
    have h := ψ'.map_smul pb.gen y
    rw [hsmulN, hsmulM, pb.lift_gen, pb.lift_gen] at h
    exact h
  · ext y
    exact LinearMap.congr_fun hψ' y

set_option backward.isDefEq.respectTransparency false in
/-- Let `σM` and `σN` be additive endomorphisms of abelian groups `M` and `N` whose first five
powers sum to zero, so that `M` and `N` are modules over `ℤ[X]/(Φ₅) ≅ ℤ[ζ₅]`. If `N` is
finitely generated and torsion-free, every surjective additive map `φ : M → N` intertwining
`σM` and `σN` has an additive section intertwining them. -/
theorem exists_section_of_sum_pow_five_eq_zero {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] [Module.IsTorsionFree ℤ N]
    (σM : M →ₗ[ℤ] M) (σN : N →ₗ[ℤ] N)
    (hM : ∑ i ∈ Finset.range 5, σM ^ i = 0) (hN : ∑ i ∈ Finset.range 5, σN ^ i = 0)
    (φ : M →ₗ[ℤ] N) (hφ : φ ∘ₗ σM = σN ∘ₗ φ) (hs : Function.Surjective φ) :
    ∃ ψ : N →ₗ[ℤ] M, ψ ∘ₗ σN = σM ∘ₗ ψ ∧ φ ∘ₗ ψ = LinearMap.id := by
  have : NumberField (CyclotomicField 5 ℚ) := IsCyclotomicExtension.numberField {5} ℚ _
  exact exists_section_of_sum_pow_five_eq_zero_aux (CyclotomicField 5 ℚ) σM σN hM hN φ hφ hs

/-- A surjective additive map intertwining endomorphisms whose first five powers sum to zero,
with finitely generated torsion-free target, has an intertwining additive section. -/
def SumPowFiveSectionStatement : Prop :=
  ∀ (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ N]
    [Module.IsTorsionFree ℤ N] (σM : M →ₗ[ℤ] M) (σN : N →ₗ[ℤ] N),
    ∑ i ∈ Finset.range 5, σM ^ i = 0 → ∑ i ∈ Finset.range 5, σN ^ i = 0 →
    ∀ φ : M →ₗ[ℤ] N, φ ∘ₗ σM = σN ∘ₗ φ → Function.Surjective φ →
      ∃ ψ : N →ₗ[ℤ] M, ψ ∘ₗ σN = σM ∘ₗ ψ ∧ φ ∘ₗ ψ = LinearMap.id

theorem sumPowFiveSection : SumPowFiveSectionStatement.{u} := by
  intro M N _ _ _ _ σM σN hM hN φ hφ hs
  exact exists_section_of_sum_pow_five_eq_zero σM σN hM hN φ hφ hs

end Langlands.LinearAlgebra
