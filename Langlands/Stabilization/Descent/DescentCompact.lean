import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Basic.Complex.Basic

/-! # Transport of the compact subgroups outside the distinguished places -/

namespace Langlands.Stabilization.Descent

universe u

/-- One place of VII.7.8. `R` and `G` model rational and geometric
points, `S` the rational simply connected cover of the centralizer. -/
structure DescentCompact where
  R : Type u
  G : Type u
  S : Type u
  X : Type u
  A : Type u
  [grpR : Group R]
  [grpG : Group G]
  [grpS : Group S]
  [grpA : Group A]
  [act : MulAction G X]
  j : R →* G
  π : S →* G
  K : Subgroup R
  O : Set X
  η : X
  i : G
  k : G
  y : G
  g : R
  h : R
  star : R
  γ : R ≃* R
  adI : A
  adM : R → A
  ω : R →* ℂˣ
  ωH : A →* ℂˣ
  fixed : i • η = η
  factor : y = i * k * j g
  transport : ∀ x, j (γ x) = k * j x * k⁻¹
  normal : ∀ x, γ x ∈ K ↔ x ∈ K
  preserves : ∀ x, k • x ∈ O ↔ x ∈ O
  integral : (j h)⁻¹ • (y⁻¹ • η) ∈ O
  base : (j star)⁻¹ • η ∈ O
  decompose : ∀ t : R, (j star)⁻¹ • η ∈ O → (j t)⁻¹ • η ∈ O →
    ∃ m : R, j m • η = η ∧ ∃ r ∈ K, t = m * star * r
  lift : ∀ m : R, j m • η = η → ∃ e : S ≃* S,
    ∀ x, π (e x) = i * j m * π x * (i * j m)⁻¹
  invariant : ∀ x, ω (γ x) = ω x
  unramified : ∀ r ∈ K, ω r = 1
  agree : ∀ m : R, j m • η = η → ωH (adM m) = ω m

attribute [instance] DescentCompact.grpR DescentCompact.grpG DescentCompact.grpS
  DescentCompact.grpA DescentCompact.act

namespace DescentCompact

variable (P : DescentCompact)

/-- Inverse image on the cover of a conjugated compact subgroup. -/
def level (a : P.G) : Subgroup P.S :=
  (P.K.map P.j).comap ((MulAut.conj a⁻¹).toMonoidHom.comp P.π)

/-- The conjugating element in the rational centralizer and its lifted action. -/
def Transports (m : P.R) : Prop :=
  P.j m • P.η = P.η ∧
  ∃ e : P.S ≃* P.S, (∀ x, P.π (e x) = P.i * P.j m * P.π x * (P.i * P.j m)⁻¹) ∧
    (P.level (P.j P.star)).map e.toMonoidHom = P.level (P.y * P.j P.h)

end DescentCompact

/-- Equation (7) and the local character calculation at the start of p. 898. -/
def DescentCompactStatement : Prop :=
  ∀ P : DescentCompact.{u}, ∃ m : P.R, P.Transports m ∧
    (∃ r ∈ P.K, P.k * P.j P.g * P.j P.h = P.j m * P.j P.star * P.j r * P.k) ∧
    P.ω m = P.ω (P.g * P.h * P.star⁻¹) ∧
    (P.ωH (P.adI * P.adM m))⁻¹ =
      P.ω P.star * (P.ω P.h)⁻¹ * (P.ωH P.adI)⁻¹ * (P.ω P.g)⁻¹

end Langlands.Stabilization.Descent
