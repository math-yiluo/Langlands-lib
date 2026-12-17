import Langlands.AlgebraicGeometry.NormalizationDefect.Algebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-! # Diagonal invariants after field extension -/

noncomputable section
universe u v w
open TensorProduct CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.DefectExtension
open Defect

section Algebra

variable {G : Type*} [Group G] {R K : Type*} [Field R] [Field K] [Algebra R K]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module K N]

omit [Group G] in
/-- A field extension preserves the fixed subspace for any family of operators.
No finite dimensionality or invertibility of the group order is required. -/
theorem fixed_rank_field (a : G → M →ₗ[R] M) (b : G → N →ₗ[K] N) (e : K ⊗[R] M ≃ₗ[K] N)
    (he : ∀ g x, e (1 ⊗ₜ[R] a g x) = b g (e (1 ⊗ₜ[R] x))) :
    Module.finrank K (fixed b) = Module.finrank R (fixed a) := by
  classical
  let B := Module.Free.chooseBasis R K
  let i := (fixed a).subtype
  let j := e.toLinearMap ∘ₗ i.baseChange K
  have hj : Function.Injective j := e.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := K) i (Submodule.subtype_injective _))
  have ht (g : G) (x : K ⊗[R] M) : e ((a g).baseChange K x) = b g (e x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k m =>
      rw [← one_mul k, mul_comm, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul,
        LinearMap.baseChange_tmul, he, map_smul, map_smul]
  have hfix : LinearMap.range j = fixed b := by
    ext y
    rw [mem_fixed]
    constructor
    · rintro ⟨x, rfl⟩ g
      have h : a g ∘ₗ i = i := LinearMap.ext fun x => (mem_fixed a _).mp x.2 g
      change b g (e (i.baseChange K x)) = e (i.baseChange K x)
      rw [← ht, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]
    · intro hy
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx (g : G) : (a g).baseChange K x = x := e.injective ((ht g x).trans (hy g))
      let c := equivFinsuppOfBasisLeft B x
      have hc (k) : c k ∈ fixed a := by
        apply (mem_fixed _ _).mpr
        intro g
        have h (z : K ⊗[R] M) :
            a g (equivFinsuppOfBasisLeft B z k) =
              equivFinsuppOfBasisLeft B ((a g).baseChange K z) k := by
          induction z using TensorProduct.inductionOn with
          | add z t hz ht => simp only [map_add, Finsupp.add_apply, hz, ht]
          | tmul r m => simp only [LinearMap.baseChange_tmul,
              equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
        exact (h x).trans (by rw [hx])
      refine ⟨∑ k ∈ c.support, B k ⊗ₜ[R] (⟨c k, hc k⟩ : fixed a), ?_⟩
      change e (i.baseChange K _) = e x
      apply congrArg e
      simp only [map_sum, LinearMap.baseChange_tmul]
      exact (equivFinsuppOfBasisLeft_symm_apply B c).symm.trans
        ((equivFinsuppOfBasisLeft B).symm_apply_apply x)
  rw [← hfix, ← (LinearEquiv.ofInjective j hj).finrank_eq, Module.finrank_baseChange]

variable {L : Type*} [AddCommGroup L] (κ : G →* (L ≃ₗ[ℤ] L))

variable [Module.Free ℤ L] [Module.Finite ℤ L]

private def dualFieldEquiv (R K L : Type*) [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L] :
    K ⊗[R] Module.Dual R (R ⊗[ℤ] L) ≃ₗ[K] Module.Dual K (K ⊗[ℤ] L) :=
  (TensorProduct.isBaseChange R (R ⊗[ℤ] L) K).toDualBaseChange ≪≫ₗ
    Module.Dual.congr (AlgebraTensorModule.cancelBaseChange ℤ R K K L)

private lemma dualFieldEquiv_apply (v : Module.Dual R (R ⊗[ℤ] L)) (l : L) :
    dualFieldEquiv R K L (1 ⊗ₜ[R] v) (1 ⊗ₜ[ℤ] l) = algebraMap R K (v (1 ⊗ₜ[ℤ] l)) := by
  change (TensorProduct.isBaseChange R (R ⊗[ℤ] L) K).toDualBaseChange (1 ⊗ₜ[R] v)
    ((AlgebraTensorModule.cancelBaseChange ℤ R K K L).symm (1 ⊗ₜ[ℤ] l)) = _
  rw [AlgebraTensorModule.cancelBaseChange_symm_tmul]
  exact ((TensorProduct.isBaseChange R (R ⊗[ℤ] L) K).toDualBaseChange_tmul 1 v
    (1 ⊗ₜ[ℤ] l)).trans (one_mul _)

/-- Diagonal invariants, with the contragredient action on the dual of the
extended lattice, have unchanged finrank under an arbitrary extension of fields. -/
theorem diagonal_rank_field (a : G → M →ₗ[R] M) (b : G → N →ₗ[K] N) (e : K ⊗[R] M ≃ₗ[K] N)
    (he : ∀ g x, e (1 ⊗ₜ[R] a g x) = b g (e (1 ⊗ₜ[R] x))) :
    Module.finrank K (fixed (R := K) (M := Module.Dual K (K ⊗[ℤ] L) ⊗[K] N) (diagonal κ b)) =
    Module.finrank R (fixed (R := R) (M := Module.Dual R (R ⊗[ℤ] L) ⊗[R] M) (diagonal κ a)) := by
  refine fixed_rank_field (M := Module.Dual R (R ⊗[ℤ] L) ⊗[R] M)
    (N := Module.Dual K (K ⊗[ℤ] L) ⊗[K] N) _ _
    (AlgebraTensorModule.distribBaseChange R K _ _ ≪≫ₗ TensorProduct.congr (dualFieldEquiv R K L) e) ?_
  intro g x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul v m =>
    simp only [diagonal, LinearEquiv.trans_apply, map_tmul,
      AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul, he]
    congr 1
    apply (TensorProduct.isBaseChange ℤ L K).algHom_ext
    intro l
    change dualFieldEquiv R K L (1 ⊗ₜ[R] _) (1 ⊗ₜ[ℤ] l) =
      dualLatticeAction K κ g (dualFieldEquiv R K L (1 ⊗ₜ[R] v)) (1 ⊗ₜ[ℤ] l)
    rw [dualLatticeAction_apply, dualFieldEquiv_apply, dualFieldEquiv_apply]
    change algebraMap R K (v (((κ g⁻¹).baseChange ℤ R L L) (1 ⊗ₜ[ℤ] l))) = _
    rw [LinearEquiv.baseChange_tmul]

end Algebra

/-- An equivariant scalar extension of the sections of the normalization
quotient identifies the two equivariant defects with dual lattice action. -/
theorem defect_eq {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    {Y Z Y' Z' : Scheme.{u}} {Γ : Type v} [Group Γ]
    (y : Y ⟶ Spec (CommRingCat.of K)) (ξ : Z ⟶ Y) (ρ : Γ →* Aut Y) (σ : Γ →* Aut Z)
    (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom)
    (hρ : ∀ g, (ρ g).asIso.hom ≫ y = y)
    (y' : Y' ⟶ Spec (CommRingCat.of K')) (ξ' : Z' ⟶ Y') (ρ' : Γ →* Aut Y') (σ' : Γ →* Aut Z')
    (hσ' : ∀ g, (σ' g).asIso.hom ≫ ξ' = ξ' ≫ (ρ' g).asIso.hom)
    (hρ' : ∀ g, (ρ' g).asIso.hom ≫ y' = y')
    {L : Type w} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : Γ →* (L ≃ₗ[ℤ] L))
    (E : K' ⊗[K] NormalizationDefectSections y ξ ≃ₗ[K'] NormalizationDefectSections y' ξ')
    (hE : ∀ g m, E (1 ⊗ₜ[K] normalizationDefectMap (ρ g).asIso.hom (σ g).asIso.hom
        (hσ g) (hρ g) m) = normalizationDefectMap (ρ' g).asIso.hom (σ' g).asIso.hom
          (hσ' g) (hρ' g) (E (1 ⊗ₜ[K] m))) :
    equivariantNormalizationDefect K y ξ ρ σ hσ hρ (dualLatticeAction K κ) =
    equivariantNormalizationDefect K' y' ξ' ρ' σ' hσ' hρ' (dualLatticeAction K' κ) := by
  exact (diagonal_rank_field κ
    (fun g => normalizationDefectMap (ρ g⁻¹).asIso.hom (σ g⁻¹).asIso.hom (hσ g⁻¹) (hρ g⁻¹))
    (fun g => normalizationDefectMap (ρ' g⁻¹).asIso.hom (σ' g⁻¹).asIso.hom (hσ' g⁻¹) (hρ' g⁻¹))
    E (fun g => hE g⁻¹)).symm

end Langlands.AlgebraicGeometry.DefectExtension
