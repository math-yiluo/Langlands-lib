import Langlands.Endoscopy.Weighted.DiagonalBranch

/-! # The commuting actions on the marked fibres -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} {P : DiagonalPencil k K n} {s : Bool}

namespace FibrePoint

@[ext] theorem ext {o o' : P.FibrePoint s} (h : ∀ x, o.val x = o'.val x) : o = o' :=
  Subtype.ext (DFunLike.ext _ _ h)

instance : Finite (P.FibrePoint s) := by
  apply Finite.of_injective (fun o : P.FibrePoint s => fun i => o.val ((P.chart s).z n i))
  intro o o' h
  apply Subtype.ext
  exact (P.chart s).hom_ext n (o.property.trans o'.property.symm) (congrFun h)

variable (o : P.FibrePoint s)

/-- Transport of a split point by a coefficient automorphism. -/
def conjugate (σ : Gal(K/k)) : P.FibrePoint s :=
  ⟨{ toRingHom := σ.toRingEquiv.toRingHom.comp (o.val.toRingHom.comp (P.transport s σ⁻¹))
     commutes' := by intro c; simp }, by
       change σ (o.val (P.transport s σ⁻¹ ((P.chart s).t n))) = 0
       rw [transport_t, o.property, map_zero]⟩

theorem conjugate_apply (σ : Gal(K/k)) (x : P.Patch s) :
    (o.conjugate σ).val x = σ (o.val (P.transport s σ⁻¹ x)) := rfl

@[simp] theorem conjugate_one : o.conjugate 1 = o := by
  apply ext
  intro x
  rw [conjugate_apply, inv_one, show P.transport s 1 x = x from (P.descent s).act_one x]
  rfl

theorem conjugate_mul (σ τ : Gal(K/k)) : o.conjugate (σ * τ) = (o.conjugate τ).conjugate σ := by
  apply ext
  intro x
  simp only [conjugate_apply, mul_inv_rev, AlgEquiv.mul_apply]
  rw [show P.transport s (τ⁻¹ * σ⁻¹) x = _ from (P.descent s).act_mul τ⁻¹ σ⁻¹ x]
  rfl

theorem conjugate_transport (σ : Gal(K/k)) (x : P.Patch s) :
    (o.conjugate σ).val (P.transport s σ x) = σ (o.val x) := by
  rw [conjugate_apply, show P.transport s σ⁻¹ (P.transport s σ x) =
    (P.descent s).act (σ⁻¹ * σ) x from ((P.descent s).act_mul _ _ _).symm,
    inv_mul_cancel, (P.descent s).act_one]

/-- Pull a point along the specified deck transformation of the ring. -/
def translate (ξ : rootsOfUnity n K) : P.FibrePoint s :=
  ⟨o.val.comp (P.scale s ξ), by simp [o.property]⟩

theorem translate_apply (ξ : rootsOfUnity n K) (x : P.Patch s) :
    (o.translate ξ).val x = o.val (P.deck s ξ x) := rfl

@[simp] theorem translate_one : o.translate 1 = o := by
  apply ext
  intro x
  simp [translate_apply]

theorem translate_mul (ξ η : rootsOfUnity n K) : o.translate (ξ * η) = (o.translate ξ).translate η := by
  apply ext
  intro x
  simp [translate_apply]

theorem conjugate_translate (σ : Gal(K/k)) (ξ : rootsOfUnity n K) :
    (o.translate ξ).conjugate σ = (o.conjugate σ).translate ξ := by
  apply ext
  intro x
  simp only [translate_apply, conjugate_apply, transport_deck]

variable [NeZero n]

theorem translate_injective : Function.Injective o.translate := by
  intro ξ η h
  exact P.deck_free s o.val.toRingHom fun x => congrArg (fun r : P.FibrePoint s => r.val x) h

theorem conjugate_atOrder (σ : Gal(K/k)) (j : ℕ) (x : P.rationalPatch s) :
    (o.conjugate σ).atOrder j x = σ (o.atOrder j x) := by
  have he := o.atOrder_transport (o.conjugate σ) σ 1 (fun a => by simp [conjugate_transport]) j x
  simpa using he.symm

theorem translate_atOrder (ξ : rootsOfUnity n K) (j : ℕ) (x : P.rationalPatch s) :
    (o.translate ξ).atOrder j x = o.atOrder j (P.rationalDeck s ξ x) :=
  (o.translate ξ).atOrder_deck o ξ (o.translate_apply ξ) _ _

end FibrePoint

variable (P s) [NeZero n]

theorem conjugate_markedPoint : (P.markedPoint s).conjugate (arithmetic k K) =
    (P.markedPoint s).translate (P.multiplier s) := by
  apply FibrePoint.ext
  intro x
  rw [FibrePoint.conjugate_apply, FibrePoint.translate_apply]
  change arithmetic k K (P.origin s _) = P.origin s _
  rw [frobenius_origin, show P.transport s (arithmetic k K) (P.transport s (arithmetic k K)⁻¹ x) =
    (P.descent s).act (arithmetic k K * (arithmetic k K)⁻¹) x from
      ((P.descent s).act_mul _ _ _).symm, mul_inv_cancel, (P.descent s).act_one]

end Langlands.Endoscopy.Weighted.DiagonalPencil
