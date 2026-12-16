import Langlands.Ngo.Local.TameQuotient
import Langlands.LocalField.TameLaurent
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Integral Kummer series and normalized root orders -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

variable {k : Type*} [Field k]

/-- Integrality over the unramified disc in the geometric generic fibre. -/
def DiscIntegral (z : Local.GeometricClosure k) : Prop :=
  letI := ((algebraMap (LaurentSeries k) (Local.GeometricClosure k)).comp
    (algebraMap (PowerSeries k) (LaurentSeries k))).toAlgebra
  IsIntegral (PowerSeries k) z

/-- Exact valuation `m / ℓ` for the normalization in which the base parameter
has valuation one. -/
def HasScaledOrder (ℓ m : ℕ) (z : Local.GeometricClosure k) : Prop :=
  0 < ℓ ∧ z ≠ 0 ∧ DiscIntegral (z ^ ℓ / Local.parameter k ^ m) ∧
    DiscIntegral (Local.parameter k ^ m / z ^ ℓ)

/-- The power series ring of the Kummer extension inside the chosen separable
closure, with the action of a specified lift of a rotation. -/
structure KummerSeries (k : Type*) [Field k] (ℓ : ℕ) (σ : Local.Inertia k) (ζ : k) where
  positive : 0 < ℓ
  embed : PowerSeries k →+* Local.GeometricClosure k
  injective : Function.Injective embed
  constants : ∀ c, embed (PowerSeries.C c) = Local.constantMap k c
  base : ∀ a, embed (PowerSeries.expand ℓ positive.ne' a) =
    algebraMap (LaurentSeries k) (Local.GeometricClosure k) (a : LaurentSeries k)
  rotate : ∀ a, σ (embed a) =
    embed (PowerSeries.mk fun j => ζ ^ j * PowerSeries.coeff j a)
  image : ∀ z, z ∈ Set.range embed ↔ DiscIntegral z ∧
    ∀ τ : Local.Inertia k, Local.ActsBy k τ ℓ 1 → τ z = z
  order : ∀ a m, HasScaledOrder ℓ m (embed a) ↔ a.order = ↑m

/-- A primitive rotation at a tame level admits power series coordinates
compatible with the normalized valuation. -/
def KummerSeriesStatement : Prop :=
  ∀ (k : Type*) [Field k] [IsAlgClosed k] (ℓ : ℕ), (ℓ : k) ≠ 0 →
    ∀ (σ : Local.Inertia k) (ζ : k), IsPrimitiveRoot ζ ℓ → Local.ActsBy k σ ℓ ζ →
      Nonempty (KummerSeries k ℓ σ ζ)

end Langlands.Ngo.DeltaCodimension
