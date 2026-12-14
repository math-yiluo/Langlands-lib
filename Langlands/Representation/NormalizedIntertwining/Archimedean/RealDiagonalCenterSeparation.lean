import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedCenterProjection
import Langlands.Representation.Archimedean.BlockEnvelopingCenterFiniteness
import Langlands.Representation.Archimedean.MatrixLeviLowestWeight
import Mathlib.RingTheory.Nullstellensatz

/-! # Separation by the projected center over an ambient character -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open MvPolynomial
attribute [local instance 100] LieRing.ofAssociativeRing

section Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ n))

/-- Every maximal ideal of the matrix product center is the kernel of evaluation
at a tuple of diagonal parameters. -/
theorem matrixLeviDiagonalCharacter_of_maximal (I : Ideal Z) (hI : I.IsMaximal) :
    ∃ μ : ∀ i, Fin (n i) → ℂ, I = RingHom.ker (matrixLeviDiagonalCharacter n μ) := by
  let P := MvPolynomial (DiagonalCoordinate n) ℂ
  let : Algebra Z P := (diagonalCenterPolynomial n).toRingHom.toAlgebra
  have : Module.Finite Z P := diagonalCenterPolynomial_finite n
  have hker : RingHom.ker (algebraMap Z P) ≤ I := by
    intro x hx
    have he : x = 0 := (diagonalCenterPolynomial_injective n) (by
      rw [map_zero]
      exact RingHom.mem_ker.mp hx)
    exact he ▸ Ideal.zero_mem _
  obtain ⟨Q,hQ,hQI⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral I hker
  obtain ⟨x,hx⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hQ
  refine ⟨fun i a => x ⟨i,a⟩, ?_⟩
  rw [← hQI]
  ext z
  rw [Ideal.mem_under,hx,MvPolynomial.mem_vanishingIdeal_singleton_iff,RingHom.mem_ker]
  rfl
end Matrix

section Extension
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
  (f : R →ₐ[ℂ] S) (χ : R →ₐ[ℂ] ℂ) (I : Ideal S)

private theorem contract_of_maximal (ψ : S →ₐ[ℂ] ℂ)
    (he : Ideal.comap f (RingHom.ker ψ) = RingHom.ker χ) : ψ.comp f = χ := by
  ext z
  have hm : z - algebraMap ℂ R (χ z) ∈ RingHom.ker χ := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,sub_self]
  rw [← he, Ideal.mem_comap,RingHom.mem_ker,map_sub,AlgHom.commutes,map_sub,AlgHom.commutes,
    Algebra.algebraMap_self,RingHom.id_apply,sub_eq_zero] at hm
  exact hm

private theorem character_separation
    (hfin : letI := f.toRingHom.toAlgebra; Module.Finite R S)
    (h : ∀ Q : Ideal S, Q.IsMaximal → Ideal.comap f Q = RingHom.ker χ → ¬ I ≤ Q) :
    ∃ z, χ z = 1 ∧ f z ∈ I := by
  let := f.toRingHom.toAlgebra
  have : Module.Finite R S := hfin
  by_contra hn
  have hle : I.under R ≤ RingHom.ker χ := by
    intro z hz
    rw [RingHom.mem_ker]
    by_contra hne
    apply hn
    refine ⟨(χ z)⁻¹ • z, ?_, ?_⟩
    · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hne]
    · rw [map_smul,Algebra.smul_def]
      exact I.mul_mem_left _ hz
  have hm : (RingHom.ker χ).IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun c => ⟨algebraMap ℂ R c,χ.commutes c⟩)
  obtain ⟨Q,hIQ,hQ,hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ I hle
  exact h Q (Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) Q (hc.symm ▸ hm)) hc hIQ
end Extension

variable {N : ℕ} (B : BlockShape N) (χ : (glReal N).envelopingCenter →ₐ[ℂ] ℂ)
  (I : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ (blockRanks B Unit)))))
local notation "M" => blockRanks B Unit
local notation "e" => LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping (realOrdinaryLieProduct N))
local notation "f" => Langlands.Algebra.RelativeEnvelopingDecomposition.centerProjection (blockEnvelopingDecomposition B (ι := Unit))

/-- An ideal meeting each diagonal character above `χ` away from its kernel
contains the projection of one ambient central element of character value one. -/
def RealDiagonalCenterSeparationStatement : Prop :=
  (∀ μ : ∀ i, Fin (M i) → ℂ,
    (matrixLeviDiagonalCharacter M μ).comp (realInducedCenterProjection B) = χ →
      ∃ y ∈ I, matrixLeviDiagonalCharacter M μ y ≠ 0) →
  ∃ z, χ z = 1 ∧ realInducedCenterProjection B z ∈ I

theorem realDiagonalCenterSeparation : RealDiagonalCenterSeparationStatement B χ I := by
  intro h
  suffices ∃ z, χ ((e).symm z) = 1 ∧ f z ∈ I by
    obtain ⟨z,hz,hi⟩ := this
    refine ⟨(e).symm z,hz,?_⟩
    change f (e ((e).symm z)) ∈ I
    rwa [AlgEquiv.apply_symm_apply]
  refine character_separation f (χ.comp (e).symm.toAlgHom) I (blockCenter_moduleFinite B) ?_
  intro Q hQ he hIQ
  obtain ⟨μ,rfl⟩ := matrixLeviDiagonalCharacter_of_maximal M Q hQ
  have ha := contract_of_maximal f _ _ he
  have hb : (matrixLeviDiagonalCharacter M μ).comp (realInducedCenterProjection B) = χ := by
    ext z
    change ((matrixLeviDiagonalCharacter M μ).comp f) (e z) = _
    rw [ha]
    exact congrArg χ ((e).symm_apply_apply z)
  obtain ⟨y,hy,hne⟩ := h μ hb
  exact hne (RingHom.mem_ker.mp (hIQ hy))

section Image
variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (A : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ (blockRanks B Unit))) →ₐ[ℂ]
    Module.End ℂ W) (S T : Submodule ℂ W)
local notation "L" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))

/-- The input space is stable under the Levi center. No stability hypothesis
on the output space is needed. -/
theorem realDiagonalCenterSeparation_image (hs : ∀ a, ∀ x ∈ S, A a x ∈ S)
    (h : ∀ μ : ∀ i, Fin (M i) → ℂ,
      (matrixLeviDiagonalCharacter M μ).comp (realInducedCenterProjection B) = χ →
        ∃ y : L, matrixLeviDiagonalCharacter M μ y ≠ 0 ∧ ∀ x ∈ S, A y x ∈ T) :
    ∃ z, χ z = 1 ∧ ∀ x ∈ S, A (realInducedCenterProjection B z) x ∈ T := by
  let J : Ideal L := {
    carrier := {y | ∀ x ∈ S, A y x ∈ T}
    zero_mem' := by simp
    add_mem' := by
      intro y z hy hz x hx
      rw [map_add,LinearMap.add_apply]
      exact T.add_mem (hy x hx) (hz x hx)
    smul_mem' := by
      intro y z hz x hx
      rw [smul_eq_mul, mul_comm, map_mul, Module.End.mul_apply]
      exact hz _ (hs y x hx) }
  apply realDiagonalCenterSeparation B χ J
  intro μ hμ
  obtain ⟨y,hy,ht⟩ := h μ hμ
  exact ⟨y,ht,hy⟩
end Image

#check RealDiagonalCenterSeparationStatement
end Langlands.NormalizedIntertwining.Archimedean
