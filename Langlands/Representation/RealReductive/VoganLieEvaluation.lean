import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismProof
import Langlands.Algebra.HarishChandra.VermaCharacter
import Langlands.Representation.RealReductive.HarishChandraParameterExistenceReductionProof

/-! # Extending partial polynomial evaluations to Harish-Chandra parameters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra Langlands.Algebra.SymmetricAlgebraCharacter
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {D : Type u} [AddCommGroup D] [Module ℂ D]
local notation "SD" => SymmetricAlgebra ℂ D

/-- A relation specifying scalar values on some polynomials, compatible with
ring operations and admitting no nonzero value at the zero polynomial. -/
structure PartialEvaluation (P : SD → ℂ → Prop) : Prop where
  scalar : ∀ c, P (algebraMap ℂ SD c) c
  add : ∀ {p q x y}, P p x → P q y → P (p + q) (x + y)
  mul : ∀ {p q x y}, P p x → P q y → P (p * q) (x * y)
  zero : ∀ {x}, P 0 x → x = 0

variable {P : SymmetricAlgebra ℂ D → ℂ → Prop} (h : PartialEvaluation P)
include h

theorem PartialEvaluation.unique {p x y} (hx : P p x) (hy : P p y) : x = y := by
  have hz := h.add hx (h.mul (h.scalar (-1)) hy)
  rw [map_neg,map_one,neg_one_mul,neg_one_mul,add_neg_cancel] at hz
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h.zero hz)

/-- The polynomials with prescribed values form a subalgebra. -/
def PartialEvaluation.domain : Subalgebra ℂ SD where
  carrier := {p | ∃ x, P p x}
  zero_mem' := ⟨0,by simpa using h.scalar 0⟩
  one_mem' := ⟨1,by simpa using h.scalar 1⟩
  add_mem' := fun ⟨_,hx⟩ ⟨_,hy⟩ => ⟨_,h.add hx hy⟩
  mul_mem' := fun ⟨_,hx⟩ ⟨_,hy⟩ => ⟨_,h.mul hx hy⟩
  algebraMap_mem' := fun c => ⟨c,h.scalar c⟩

/-- A partial evaluation on a subalgebra containing a ring of integrality
is realized by evaluation at a single point. -/
theorem PartialEvaluation.exists_lift [FiniteDimensional ℂ D] (R : Subalgebra ℂ SD)
    [Algebra.IsIntegral R SD] (hr : ∀ p ∈ R, ∃ x, P p x) :
    ∃ Λ : Module.Dual ℂ D, ∀ p x, P p x → SymmetricAlgebra.lift Λ p = x := by
  let S := h.domain
  have hs : R ≤ S := hr
  have ht : Algebra.IsIntegral S SD := ⟨fun a =>
    IsIntegral.map_of_comp_eq (Subalgebra.inclusion hs).toRingHom (RingHom.id SD)
      rfl (Algebra.IsIntegral.isIntegral (R := R) a)⟩
  have hv (s : S) : ∃ x, P s.val x := s.property
  choose v hv using hv
  let ψ : S →ₐ[ℂ] ℂ := {
    toFun := v
    map_zero' := h.unique (hv _) (by simpa using h.scalar 0)
    map_one' := h.unique (hv _) (by simpa using h.scalar 1)
    map_add' := fun p q => h.unique (hv _) (h.add (hv p) (hv q))
    map_mul' := fun p q => h.unique (hv _) (h.mul (hv p) (hv q))
    commutes' := fun c => h.unique (hv _) (h.scalar c) }
  obtain ⟨Λ,hΛ⟩ := exists_lift_eq_of_isIntegral S ψ
  refine ⟨Λ,fun p x hx => ?_⟩
  let s : S := ⟨p,x,hx⟩
  exact (hΛ s).trans (h.unique (hv s) hx)

omit h
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (hC : IsSplitCartan H) {Y : H} (hY : IsRealRegular H Y)
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)
local notation "S" => SymmetricAlgebra ℂ H

/-- All Verma characters for one positive system together separate central elements. -/
theorem zero_of_vermaCharacter (z : Z)
    (hz : ∀ μ, vermaCharacter hC hY μ z = 0) : z = 0 := by
  obtain ⟨e,he⟩ := harishChandraIsomorphism L H hC
  obtain ⟨B⟩ := hC.nonempty_weightBasis
  apply e.injective
  rw [map_zero]
  apply Subtype.ext
  apply symmetricAlgebra_eval_ext
  intro Λ
  rw [ZeroMemClass.coe_zero,map_zero]
  exact (vermaCharacter_eq hC hY _ (he B Y hY Λ z)).symm.trans (hz _)

/-- Prescribing all central values in a partial evaluation leaves a common
Harish-Chandra parameter satisfying every extra polynomial condition. -/
theorem exists_parameter_of_evaluation (B : WeightBasis H) (ψ : Z →ₐ[ℂ] ℂ)
    {F : S → ℂ → Prop} (hf : PartialEvaluation F)
    (hc : ∀ (z : Z) (p : S), (∀ Λ : Module.Dual ℂ H,
      vermaCharacter hC hY (Λ + B.rho Y) z = SymmetricAlgebra.lift Λ p) → F p (ψ z)) :
    ∃ Λ : Module.Dual ℂ H, IsHarishChandraParameter H Λ ψ ∧
      ∀ p x, F p x → SymmetricAlgebra.lift Λ p = x := by
  obtain ⟨e,he⟩ := harishChandraIsomorphism L H hC
  have hz (z : Z) : F (e z) (ψ z) := hc z _ fun Λ =>
    vermaCharacter_eq hC hY _ (he B Y hY Λ z)
  have := hC.finite_rootReflectionGroup
  have := invariantPolynomialFinite ℂ L H
  have : Algebra.IsIntegral (reflectionInvariantSubalgebra H) S :=
    Algebra.IsIntegral.of_finite _ _
  obtain ⟨Λ,hΛ⟩ := hf.exists_lift (reflectionInvariantSubalgebra H) (by
    intro p hp
    let q : reflectionInvariantSubalgebra H := ⟨p,hp⟩
    have hq := hz (e.symm q)
    rw [e.apply_symm_apply] at hq
    exact ⟨_,hq⟩)
  refine ⟨Λ,⟨B,Y,hY,?_⟩,hΛ⟩
  intro z
  have hs := he B Y hY Λ z
  rwa [hΛ _ _ (hz z)] at hs

end Langlands.RealReductive.VoganLieResolution
