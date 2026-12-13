import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.Archimedean.BGChaseReps

/-! # Finite-dimensional Lie quotients of scalar infinitesimal character -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {V : Type w} [AddCommGroup V] [Module ℂ V]
  (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- A nonzero finite-dimensional complex Lie module has a nonzero quotient
with scalar infinitesimal character. No compact action is required. -/
def FiniteLieCharacterQuotientStatement : Prop :=
  ∀ [FiniteDimensional ℂ V] [Nontrivial V],
  ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (_ : Nontrivial W) (τ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (q : V →ₗ[ℂ] W)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ), Function.Surjective q ∧
      (∀ X x, q (π X x) = τ X (q x)) ∧ HasSpecifiedInfinitesimalCharacter R τ χ

theorem finiteLieCharacterQuotient : FiniteLieCharacterQuotientStatement R π := by
  classical
  intro _ _
  let P (n : ℕ) := ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℂ W)
    (_ : FiniteDimensional ℂ W) (_ : Nontrivial W)
    (τ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (q : V →ₗ[ℂ] W),
    Module.finrank ℂ W = n ∧ Function.Surjective q ∧ ∀ X x, q (π X x) = τ X (q x)
  have hP : ∃ n, P n := ⟨_, V, inferInstance, inferInstance, inferInstance, inferInstance,
    π, LinearMap.id, rfl, Function.surjective_id, fun _ _ => rfl⟩
  obtain ⟨W, _, _, _, _, τ, q, hdim, hsurj, he⟩ := Nat.find_spec hP
  suffices h : HasInfinitesimalCharacter τ by
    obtain ⟨χ, hχ⟩ := exists_hasSpecifiedInfinitesimalCharacter R τ h
    exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, τ, q, χ, hsurj, he, hχ⟩
  intro z hz
  let T := lift ℂ τ z
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  refine ⟨c, sub_eq_zero.mp ?_⟩
  let D := T - algebraMap ℂ (Module.End ℂ W) c
  change D = 0
  have hD (X : R.complexLieAlgebra) (y : W) : D (τ X y) = τ X (D y) := by
    have hcomm : T * τ X = τ X * T := by
      have h := congrArg (lift ℂ τ) (Subalgebra.mem_center_iff.mp hz (ι ℂ X)).symm
      simpa only [T, map_mul, lift_ι_apply] using h
    simp only [D, LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, map_smul]
    rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply]
  have hstable (X : R.complexLieAlgebra) : ∀ y ∈ LinearMap.range D, τ X y ∈ LinearMap.range D := by
    rintro _ ⟨y, rfl⟩
    exact ⟨τ X y, hD X y⟩
  have hlt : Module.finrank ℂ (LinearMap.range D) < Nat.find hP := by
    rw [← hdim]
    apply Submodule.finrank_lt
    intro htop
    have hinj := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp htop)
    apply hx.2
    apply hinj
    rw [map_zero]
    exact sub_eq_zero.mpr hx.apply_eq_smul
  rcases subsingleton_or_nontrivial (LinearMap.range D) with hs | hn
  · exact LinearMap.ext fun y => congrArg Subtype.val (Subsingleton.elim (D.rangeRestrict y) 0)
  · apply False.elim (Nat.find_min hP hlt ?_)
    refine ⟨LinearMap.range D, inferInstance, inferInstance, inferInstance, hn,
      BGChase.restrictLie τ _ hstable, D.rangeRestrict.comp q, rfl,
      (LinearMap.range_eq_top.mp D.range_rangeRestrict).comp hsurj, fun X y => Subtype.ext ?_⟩
    change D (q (π X y)) = τ X (D (q y))
    rw [he, hD]

#check FiniteLieCharacterQuotientStatement

end Langlands.RealReductive
