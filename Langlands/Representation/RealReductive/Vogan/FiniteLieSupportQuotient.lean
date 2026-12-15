import Langlands.Representation.RealReductive.Vogan.ThetaParabolicFiniteLayer

/-! # Finite-dimensional central support by quotients -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Langlands.RealReductive
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Algebra Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {V : Type w} [AddCommGroup V] [Module ℂ V]
  (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)

/-- For a finite-dimensional Lie representation, each character vanishing on
its central annihilator is the infinitesimal character of a nonzero quotient. -/
def FiniteLieSupportQuotientStatement : Prop :=
  ∀ [FiniteDimensional ℂ V],
  (∀ z : R.envelopingCenter, (∀ y, lift ℂ π z.val y = 0) → χ z = 0) →
  ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (_ : Nontrivial W) (τ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W),
    Function.Surjective f ∧ (∀ X x, f (π X x) = τ X (f x)) ∧ HasSpecifiedInfinitesimalCharacter R τ χ

theorem finiteLieSupportQuotient : FiniteLieSupportQuotientStatement R π χ := by
  classical
  intro _ hχ
  let Z (z : R.envelopingCenter) := lift ℂ π z.val
  let P (n : ℕ) := ∃ z : R.envelopingCenter, χ z ≠ 0 ∧ Module.finrank ℂ (LinearMap.range (Z z)) = n
  have hP : ∃ n, P n := ⟨_,1,by simp,rfl⟩
  obtain ⟨z,hz,hn⟩ := Nat.find_spec hP
  let U := LinearMap.range (Z z)
  have hU : Nontrivial U := by
    by_contra! h
    apply hz
    apply hχ
    intro y
    exact congrArg Subtype.val (Subsingleton.elim ((Z z).rangeRestrict y) (0 : U))
  have hZ (X) (y) : Z z (π X y) = π X (Z z y) := by
    have he := congrArg (lift ℂ π) (Subalgebra.mem_center_iff.mp z.property (ι ℂ X)).symm
    simpa only [map_mul, Module.End.mul_apply, Z, lift_ι_apply] using LinearMap.congr_fun he y
  have hu (X) (y) (hy : y ∈ U) : π X y ∈ U := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨π X x, hZ X x⟩
  let ρ := BGChase.restrictLie π U hu
  obtain ⟨W,_,_,_,_,τ,q,ψ,hs,hq,hψ⟩ := finiteLieCharacterQuotient R ρ
  let f := q.comp (Z z).rangeRestrict
  have hf (X x) : f (π X x) = τ X (f x) := by
    refine Eq.trans (congrArg q (show (Z z).rangeRestrict (π X x) = ρ X ((Z z).rangeRestrict x) from
      Subtype.ext (hZ X x))) (hq _ _)
  have hk (a : R.envelopingCenter) (ha : ψ a = 0) : χ a = 0 := by
    by_contra h
    have hr : LinearMap.range (Z (z*a)) ≤ U := by
      rintro _ ⟨x,rfl⟩
      exact ⟨Z a x, by simp only [Z, Subalgebra.coe_mul, map_mul, Module.End.mul_apply]⟩
    have he : LinearMap.range (Z (z*a)) = U := by
      by_contra hne
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hr hne)
      exact (Nat.find_min hP (hlt.trans_eq hn)) ⟨z*a, by rw [map_mul]; exact mul_ne_zero hz h, rfl⟩
    obtain ⟨y,hy⟩ := exists_ne (0 : W)
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨v,hv⟩ := (show x.val ∈ LinearMap.range (Z (z*a)) from he.symm ▸ x.property)
    have hex : (Z z).rangeRestrict (Z a v) = x := by
      apply Subtype.ext
      change Z z (Z a v) = x.val
      simpa only [Z, Subalgebra.coe_mul, map_mul, Module.End.mul_apply] using hv
    apply hy
    rw [← hex]
    change f (lift ℂ π a.val v) = 0
    rw [lift_apply_map_of_intertwines π τ f hf, hψ a, ha, map_zero, LinearMap.zero_apply]
  have heq : χ = ψ := by
    ext a
    have h := hk (a - algebraMap ℂ _ (ψ a)) (by simp)
    simpa [sub_eq_zero] using h
  rw [heq]
  exact ⟨W,inferInstance,inferInstance,inferInstance,inferInstance,τ,f,
    hs.comp (show Function.Surjective (Z z).rangeRestrict from fun x => by
      obtain ⟨y,hy⟩ := x.property
      exact ⟨y,Subtype.ext hy⟩),hf,hψ⟩

#check FiniteLieSupportQuotientStatement
end Langlands.RealReductive
