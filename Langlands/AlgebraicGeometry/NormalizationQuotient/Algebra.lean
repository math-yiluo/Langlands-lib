import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import StacksFrontier.RingTheory.FinitePresentation.Relative

/-! # Finite presentation and projectivity of cokernels over the base ring -/

open TensorProduct Function
open scoped Polynomial
universe u
namespace Langlands.AlgebraicGeometry.NormalizationQuotient

section
variable {R M N Q : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]

private lemma injective_twice (S K : Type u) [CommRing S] [Algebra R S]
    [Field K] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    (f : M →ₗ[R] N) (hf : Injective (f.lTensor K)) :
    Injective ((f.baseChange S).lTensor K) := by
  let e := AlgebraTensorModule.cancelBaseChange R S K K M
  let e' := AlgebraTensorModule.cancelBaseChange R S K K N
  have h (x : K ⊗[S] (S ⊗[R] M)) :
      e' ((f.baseChange S).lTensor K x) = f.lTensor K (e x) := by
    induction x using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | tmul k m =>
      induction m using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [tmul_add, map_add, h₁, h₂]
      | tmul s m => simp [e, e']
  intro x y hxy
  exact e.injective (hf (by rw [← h, ← h, hxy]))

lemma projective_of_injective_fibres (f : M →ₗ[R] N) (g : N →ₗ[R] Q)
    (h : Exact f g) (hg : Surjective g) [Module.Flat R N] [Module.FinitePresentation R Q]
    (hf : ∀ (K : Type u) [Field K] [Algebra R K], Injective (f.lTensor K)) :
    Module.Projective R Q := by
  apply Module.projective_of_localization_maximal
  intro I hI
  let S := Localization.AtPrime I
  let K := IsLocalRing.ResidueField S
  have hfg : Exact (f.baseChange S) (g.baseChange S) := lTensor_exact S h hg
  have hinj := injective_twice S K f (hf K)
  have : Module.Free S (S ⊗[R] Q) := by
    apply Module.free_of_maximalIdeal_rTensor_injective
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact lTensor_injective_of_exact_of_exact_of_rTensor_injective hfg
      (LinearMap.baseChange_surjective S hg)
      (LinearMap.exact_subtype_mkQ (IsLocalRing.maximalIdeal S)) (Submodule.mkQ_surjective _)
      ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp hinj)
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
  exact Module.Projective.of_equiv (LocalizedModule.equivTensorProduct I.primeCompl Q).symm
end

section
variable {R P D Q : Type u} [CommRing R] [CommRing P] [Algebra R P]
  [CommRing D] [Algebra R D] [Module.Finite R D] [Algebra.FinitePresentation R P]

private lemma finite_quotient (φ : P →ₐ[R] D) :
    ∃ J : Ideal P, J.FG ∧ J ≤ RingHom.ker φ ∧ Module.Finite R (P ⧸ J) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := P)
  let F (x : P) := minpoly R (φ x)
  let z (x : P) := Polynomial.aeval x (F x)
  let J : Ideal P := Ideal.span (z '' (s : Set P))
  refine ⟨J, Submodule.fg_span (s.finite_toSet.image z), Ideal.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    change φ (Polynomial.aeval x (F x)) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval _ _
  · let q := Ideal.Quotient.mkₐ R J
    have hgen : Algebra.adjoin R (q '' (s : Set P)) = ⊤ := by
      rw [← AlgHom.map_adjoin, hs, Algebra.map_top]
      exact q.range_eq_top.mpr Ideal.Quotient.mk_surjective
    have hfin : Module.Finite R (Algebra.adjoin R (q '' (s : Set P))) := by
      apply Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.image q)
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨F x, minpoly.monic (Algebra.IsIntegral.isIntegral (R := R) (φ x)), ?_⟩
      change Polynomial.aeval (q x) (F x) = 0
      rw [Polynomial.aeval_algHom_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨x, hx, rfl⟩)
    rw [hgen] at hfin
    exact Module.Finite.equiv Subalgebra.topEquiv.toLinearEquiv

private lemma finitePresentation_of_finite_action [AddCommGroup Q] [Module R Q]
    [Module P Q] [IsScalarTower R P Q] [Module.FinitePresentation P Q] (φ : P →ₐ[R] D)
    (h : ∀ p, φ p = 0 → ∀ x : Q, p • x = 0) : Module.FinitePresentation R Q := by
  obtain ⟨J, hJ, hle, hfin⟩ := finite_quotient φ
  have hT : Module.IsTorsionBySet P Q (J : Set P) := fun x a => h a (hle a.prop) x
  let := hT.module
  have : IsScalarTower R (P ⧸ J) Q := hT.isScalarTower
  have : Algebra.FinitePresentation R (P ⧸ J) := .quotient hJ
  have : Module.FinitePresentation R (P ⧸ J) := .of_finite_of_finitePresentation _ _
  have : Module.FinitePresentation (P ⧸ J) Q :=
    Module.finitePresentation_of_compHom (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
      (inferInstanceAs (Module.FinitePresentation P Q))
  exact .trans R Q (P ⧸ J)
end
section
variable (R : Type u) {A B Q : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [AddCommGroup Q] [Module A Q] [Module R Q] [IsScalarTower R A Q]
    [Algebra.FiniteType R A] [Algebra.FinitePresentation R B] [Module.Finite A B]

lemma finitePresentation_cokernel (g : B →ₗ[A] Q)
    (h : Exact (Algebra.linearMap A B) g) (hg : Surjective g)
    [Module.Finite R (A ⧸ Module.annihilator A Q)] : Module.FinitePresentation R Q := by
  obtain ⟨n, α, hα⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R A)
  let P := MvPolynomial (Fin n) R
  let := α.toRingHom.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq' α.comp_algebraMap.symm
  let : Algebra P B := ((algebraMap A B).comp α.toRingHom).toAlgebra
  have : IsScalarTower P A B := .of_algebraMap_eq' rfl
  have : IsScalarTower R P B := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply R P A,
      IsScalarTower.algebraMap_apply P A B]
  let : Module P Q := Module.compHom Q α.toRingHom
  have : IsScalarTower P A Q := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R P Q := .of_algebraMap_smul fun r q => by
    change (algebraMap P A (algebraMap R P r)) • q = _
    rw [← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have : Module.Finite P A := Module.Finite.of_surjective (Algebra.linearMap P A) hα
  have : Module.Finite P B := Module.Finite.trans A B
  have : Algebra.FinitePresentation P B :=
    .of_restrict_scalars_finitePresentation R P B
  have : Module.FinitePresentation P B := .of_finite_of_finitePresentation _ _
  have : Module.FinitePresentation P Q := by
    refine Module.finitePresentation_of_surjective (g.restrictScalars P) hg ?_
    have he : Exact ((Algebra.linearMap A B).restrictScalars P) (g.restrictScalars P) := h
    rw [he.linearMap_ker_eq, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  apply finitePresentation_of_finite_action ((Ideal.Quotient.mkₐ R (Module.annihilator A Q)).comp α)
  intro p hp q
  exact Module.mem_annihilator.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp) q
end

end Langlands.AlgebraicGeometry.NormalizationQuotient
