import Langlands.Algebra.HarishChandra.InvariantPolynomialFinite
import Langlands.Algebra.HarishChandra.SplitCartanWeyl
import Langlands.Algebra.SymmetricAlgebraIntegralCharacter
import Langlands.Representation.RealReductive.HarishChandraParameterExistenceReductionStatement

/-! # Harish-Chandra parameters from the Harish-Chandra isomorphism: the proof -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Algebra.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

/-- Every root has a point of `𝔥` where its real part does not vanish. -/
theorem exists_weightBasis_re_ne_zero (B : WeightBasis H) {a : Fin B.n} (ha : ⇑(B.w a) ≠ 0) :
    ∃ Y : H, (B.w a Y).re ≠ 0 := by
  obtain ⟨Y, hY⟩ : ∃ Y, B.w a Y ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  by_cases hre : (B.w a Y).re = 0
  · refine ⟨Complex.I • Y, ?_⟩
    have him : (B.w a Y).im ≠ 0 := fun h => hY (Complex.ext hre h)
    rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, hre]
    simpa using him
  · exact ⟨Y, hre⟩

/-- A split Cartan subalgebra of a finite-dimensional complex Lie algebra has a real-regular
element. -/
theorem exists_isRealRegular [FiniteDimensional ℂ L] (hC : IsSplitCartan H) :
    ∃ X : H, IsRealRegular H X := by
  classical
  obtain ⟨B⟩ := hC.nonempty_weightBasis
  obtain ⟨X, hX⟩ := exists_forall_ne_zero_of_real_linear
    (Finset.univ.filter fun a => ⇑(B.w a) ≠ 0) (fun a (Y : H) => (B.w a Y).re)
    (fun a Y Z => by simp only [map_add, Complex.add_re])
    (fun a r Y => by simp only [map_smul, smul_eq_mul, Complex.re_ofReal_mul])
    (fun a ha => exists_weightBasis_re_ne_zero B (Finset.mem_filter.mp ha).2)
  exact ⟨X, (B.isRealRegular_iff X).mpr fun a ha => hX a (Finset.mem_filter.mpr ⟨by simp, ha⟩)⟩

/-- A Harish-Chandra isomorphism onto the root-reflection invariants, over which `S(𝔥)` is
integral, gives every character of the center a Harish-Chandra parameter. -/
theorem exists_isHarishChandraParameter_of_isomorphism [FiniteDimensional ℂ L]
    (hC : IsSplitCartan H)
    (hc : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) ≃ₐ[ℂ]
      reflectionInvariantSubalgebra H)
    (hcong : ∀ (B : WeightBasis H) (X : H), IsRealRegular H X →
      ∀ (Λ : H →ₗ[ℂ] ℂ) (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)),
        (z : UniversalEnvelopingAlgebra ℂ L) -
            algebraMap ℂ (UniversalEnvelopingAlgebra ℂ L)
              (SymmetricAlgebra.lift Λ (hc z : SymmetricAlgebra ℂ H)) ∈
          vermaIdeal H X (Λ + B.rho X))
    [Algebra.IsIntegral (reflectionInvariantSubalgebra H) (SymmetricAlgebra ℂ H)]
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ) :
    ∃ Λ : H →ₗ[ℂ] ℂ, IsHarishChandraParameter H Λ χ := by
  obtain ⟨Λ, hΛ⟩ := Langlands.Algebra.SymmetricAlgebraCharacter.exists_lift_eq_of_isIntegral
    (reflectionInvariantSubalgebra H) (χ.comp hc.symm.toAlgHom)
  obtain ⟨B⟩ := hC.nonempty_weightBasis
  obtain ⟨X, hX⟩ := exists_isRealRegular hC
  refine ⟨Λ, B, X, hX, fun z => ?_⟩
  have h := hcong B X hX Λ z
  rwa [hΛ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h

/-- The Harish-Chandra isomorphism implies that every character of the center of `U(𝔤)` has a
Harish-Chandra parameter on a split Cartan subalgebra (Knapp 1986, Proposition 8.21). -/
theorem harishChandraParameterExistenceReduction :
    HarishChandraParameterExistenceReductionStatement.{u} := by
  intro hHC L _ _ _ H hC χ
  obtain ⟨hc, hcong⟩ := hHC L H hC
  have := hC.finite_rootReflectionGroup
  have := invariantPolynomialFinite ℂ L H
  have : Algebra.IsIntegral (reflectionInvariantSubalgebra H) (SymmetricAlgebra ℂ H) :=
    Algebra.IsIntegral.of_finite _ _
  exact exists_isHarishChandraParameter_of_isomorphism hC hc hcong χ

end Langlands.RealReductive
