import Langlands.Stabilization.Descent.DescentCompact
import Mathlib.Algebra.BigOperators.Finprod

/-! # The change in transfer factors outside the distinguished places -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Function

universe u v

/-- The endoscopic argument is fixed. The local factor depends on the
normalizing subgroup on the cover and on the matching element. -/
structure DescentFactor (P : DescentCompact) where
  Δ : Subgroup P.S → P.S → ℂ
  x : P.S
  ad : P.R → P.S ≃* P.S
  lift : ∀ m, P.j m • P.η = P.η → ∀ t,
    P.π (ad m t) = P.i * P.j m * P.π t * (P.i * P.j m)⁻¹
  transport : ∀ m, P.j m • P.η = P.η →
    Δ ((P.level (P.j P.star)).map (ad m).toMonoidHom) (ad m x) = Δ (P.level (P.j P.star)) x
  covariance : ∀ m, P.j m • P.η = P.η →
    Δ (P.level (P.y * P.j P.h)) (ad m x) =
      (↑(P.ωH (P.adI * P.adM m))⁻¹ : ℂ) * Δ (P.level (P.y * P.j P.h)) x
  nonzero : Δ (P.level (P.y * P.j P.h)) x ≠ 0

/-- Old local factor divided by the one for the transported subgroup. -/
def DescentFactor.ratio {P : DescentCompact} (D : DescentFactor P) : ℂ :=
  D.Δ (P.level (P.j P.star)) D.x / D.Δ (P.level (P.y * P.j P.h)) D.x

/-- Local data at all places outside V, with unramified character values
away from a finite set for each of the four adelic arguments. -/
structure DescentOutside (W : Type v) where
  P : W → DescentCompact.{u}
  D : ∀ w, DescentFactor (P w)
  hFinite : HasFiniteMulSupport (fun w => (P w).ω (P w).h)
  starFinite : HasFiniteMulSupport (fun w => (P w).ω (P w).star)
  iFinite : HasFiniteMulSupport (fun w => (P w).ωH (P w).adI)
  gFinite : HasFiniteMulSupport (fun w => (P w).ω (P w).g)

namespace DescentOutside

variable {W : Type v} (L : DescentOutside.{u,v} W)

def h : ℂˣ := ∏ᶠ w, (L.P w).ω (L.P w).h
def star : ℂˣ := ∏ᶠ w, (L.P w).ω (L.P w).star
def i : ℂˣ := ∏ᶠ w, (L.P w).ωH (L.P w).adI
def g : ℂˣ := ∏ᶠ w, (L.P w).ω (L.P w).g

/-- Scalar changing the normalization at the places in V. -/
def change : ℂ := ∏ᶠ w, (L.D w).ratio

end DescentOutside

/-- Outside-place calculation of VII.7.8 between (7) and (8). -/
def DescentFactorsStatement : Prop :=
  ∀ (W : Type v) (L : DescentOutside.{u,v} W),
    (∀ w, ∃ m, (L.P w).Transports m ∧
      (L.D w).ratio = (↑((L.P w).ωH ((L.P w).adI * (L.P w).adM m))⁻¹ : ℂ)) ∧
    HasFiniteMulSupport (fun w => (L.D w).ratio) ∧
    L.change = (↑(L.star * L.h⁻¹ * L.i⁻¹ * L.g⁻¹) : ℂ)

end Langlands.Stabilization.Descent
