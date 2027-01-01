import Langlands.Geometry.Building.TameDescent.LiftedFieldAction
import Langlands.Geometry.Building.KPLocalCoordinateValuationComparison

/-! # Order comparison along embeddings of maximal unramified fields -/

noncomputable section

universe u

open scoped ValuativeRel
open Langlands.LocalField Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 100000

private theorem norm_nonzero {k M : Type u} [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] {x : M} (hx : x ≠ 0) : Algebra.norm k x ≠ 0 :=
  Algebra.norm_ne_zero_iff.mpr hx

section Valuations

open MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]

local notation "K" => inertiaFixedField F
local notation "L" => inertiaFixedField l
local notation "Ω" => SeparableClosure F
local notation "Ω'" => SeparableClosure l
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "ν'" => algebraicExtensionAddValuation l Ω'

private theorem geometric_order (a : Kˣ) :
    ν (algebraMap K Ω a) = (IntegerValuation.order (valuation F) a : WithTop ℝ) := by
  rw [geometricAddValuation_base F a.ne_zero, IntegerValuation.order,
    IntegerValuation.orderUnits_toAdd]

variable [Algebra (inertiaFixedField F) (inertiaFixedField l)]
  [FiniteDimensional (inertiaFixedField F) (inertiaFixedField l)]
  [IsGalois (inertiaFixedField F) (inertiaFixedField l)]

/-- The lower geometric order along any embedding of the upper maximal unramified
field tests the intrinsic upper order with the depth multiplied by `e`. -/
theorem MaximalUnramified.geometricDepth_embedding_iff {e : ℕ} (he : 0 < e)
    (hord : ∀ a : Kˣ, IntegerValuation.order (valuation l)
        (Units.map (algebraMap K L).toMonoidHom a) =
      (e : ℝ) * IntegerValuation.order (valuation F) a)
    (τ : L →ₐ[K] Ω) (x : L) (r : ℝ) :
    (r : WithTop ℝ) ≤ ν (τ x) ↔
      (((e : ℝ) * r : ℝ) : WithTop ℝ) ≤ ν' (algebraMap L Ω' x) := by
  by_cases hx : x = 0
  · simp [hx]
  let w := (ν').comap (algebraMap L Ω')
  have hw (a : Lˣ) : w (a : L) = (IntegerValuation.order (valuation l) a : WithTop ℝ) :=
    geometric_order l a
  have hi (σ : L ≃ₐ[K] L) (y : L) : w (σ y) = w y := by
    by_cases hy : y = 0
    · simp [hy]
    let a := Units.mk0 y hy
    exact (hw (Units.map σ.toMonoidHom a)).trans
      ((congrArg (fun z : ℝ => (z : WithTop ℝ))
        (LiftComparison.order_invariant l σ.toRingEquiv a)).trans (hw a).symm)
  have hj (σ : Ω ≃ₐ[K] Ω) (y : Ω) : ν (σ y) = ν y :=
    algebraicExtensionAddValuation_invariant F Ω (σ.restrictScalars F) y
  have : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  have h₁ := FieldTheory.addValuation_norm_of_invariant (ν) hj τ x
    (IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable K x))
  have h₂ := FieldTheory.addValuation_norm_of_invariant w hi (AlgHom.id K L) x
    (Normal.splits (IsGalois.to_normal : Normal K L) x)
  let a := Units.mk0 (Algebra.norm K x) (norm_nonzero (k := K) hx)
  have ha : (IntegerValuation.order (valuation F) a : WithTop ℝ) =
      Module.finrank K L • ν (τ x) := (geometric_order F a).symm.trans h₁
  have hb : (((e : ℝ) * IntegerValuation.order (valuation F) a : ℝ) : WithTop ℝ) =
      Module.finrank K L • w x := by
    rw [← hord, ← hw]
    exact h₂
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ((ν).ne_top_iff.mpr ((map_ne_zero τ).mpr hx))
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hx)
  rw [← ht, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul] at ha
  rw [← hs, ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul, ha, mul_left_comm] at hb
  have hts := mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    (Module.finrank_pos (R := K) (M := L)).ne' : (Module.finrank K L : ℝ) ≠ 0) hb
  change (r : WithTop ℝ) ≤ ν (τ x) ↔ _ ≤ w x
  rw [← ht, ← hs, ← hts, WithTop.coe_le_coe, WithTop.coe_le_coe,
    mul_le_mul_iff_of_pos_left (show (0 : ℝ) < e from by exact_mod_cast he)]

end Valuations

end Langlands.Geometry.Building
