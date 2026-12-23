import Langlands.Endoscopy.Weighted.DiagonalGeometry
import Langlands.Endoscopy.Weighted.DiagonalExpansion

/-! # Galois and deck actions on the formal branches of the pencil -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField PowerSeries

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (s : Bool)

/-- A point over the parameter origin of one of the two charts. -/
def FibrePoint := {o : P.Patch s →ₐ[K] K // o ((P.chart s).t n) = 0}

variable [NeZero n]

def markedPoint : P.FibrePoint s := ⟨P.origin s, P.origin_t s⟩

variable {P s}
namespace FibrePoint

variable (o : P.FibrePoint s)

/-- Expansion in the parameter on the split patch. -/
def expand : P.Patch s →ₐ[K] PowerSeries K :=
  (P.chart s).expansion P.primitive.neZero'.out o.val o.property

@[simp] theorem expand_t : o.expand ((P.chart s).t n) = X := by simp [expand]

@[simp] theorem constantCoeff_expand (x : P.Patch s) : constantCoeff (o.expand x) = o.val x := by
  simp [expand]

/-- Expansion restricted to the descended ring. -/
def series : P.rationalPatch s →ₐ[k] PowerSeries K :=
  (o.expand.restrictScalars k).comp (P.rationalPatch s).val

@[simp] theorem series_parameter : o.series (P.parameter s) = X := o.expand_t

@[simp] theorem constantCoeff_series (x : P.rationalPatch s) : constantCoeff (o.series x) = o.val x.val :=
  o.constantCoeff_expand _

/-- The coefficient maps are linear over the base field. -/
def atOrder (j : ℕ) : P.rationalPatch s →ₗ[k] K :=
  ((coeff j : PowerSeries K →ₗ[K] K).restrictScalars k).comp o.series.toLinearMap

theorem atOrder_apply (j : ℕ) (x : P.rationalPatch s) : o.atOrder j x = coeff j (o.series x) := rfl

@[simp] theorem atOrder_zero (x : P.rationalPatch s) : o.atOrder 0 x = o.val x.val := by
  rw [atOrder_apply, coeff_zero_eq_constantCoeff, constantCoeff_series]

/-- The relation on constant points determines transport of the entire series. -/
theorem atOrder_transport (o' : P.FibrePoint s) (σ : Gal(K/k)) (ξ : rootsOfUnity n K)
    (h : ∀ x, σ (o.val x) = o'.val (P.deck s ξ (P.transport s σ x)))
    (j : ℕ) (x : P.rationalPatch s) :
    σ (o.atOrder j x) = o'.atOrder j (P.rationalDeck s ξ x) := by
  let f := PowerSeries.map σ.toRingEquiv.toRingHom
  have he : f.comp o.expand.toRingHom = o'.expand.toRingHom.comp
      ((P.scale s ξ).toRingHom.comp (P.transport s σ)) := by
    apply (P.chart s).expansion_ext P.primitive.neZero'.out
    · intro a; simp [f]
    · simp [f]
    · simp [f]
    · intro a
      change σ (constantCoeff (o.expand a)) = constantCoeff (o'.expand (P.deck s ξ (P.transport s σ a)))
      rw [constantCoeff_expand, constantCoeff_expand, h]
  have hx := DFunLike.congr_fun he x.val
  change f (o.expand x.val) = o'.expand (P.deck s ξ (P.transport s σ x.val)) at hx
  rw [show P.transport s σ x.val = x.val from x.property σ] at hx
  exact congrArg (coeff j) hx

theorem atOrder_deck (o' : P.FibrePoint s) (ξ : rootsOfUnity n K)
    (h : ∀ x, o.val x = o'.val (P.deck s ξ x)) (j : ℕ) (x : P.rationalPatch s) :
    o.atOrder j x = o'.atOrder j (P.rationalDeck s ξ x) := by
  apply o.atOrder_transport o' 1 ξ _ j x
  intro a
  rw [show P.transport s 1 a = a from (P.descent s).act_one a]
  exact h a

end FibrePoint

variable (P s)

theorem frobenius_atOrder (j : ℕ) (x : P.rationalPatch s) :
    arithmetic k K ((P.markedPoint s).atOrder j x) =
      (P.markedPoint s).atOrder j (P.rationalDeck s (P.multiplier s) x) :=
  (P.markedPoint s).atOrder_transport _ _ _ (P.frobenius_origin s) _ _

end Langlands.Endoscopy.Weighted.DiagonalPencil
