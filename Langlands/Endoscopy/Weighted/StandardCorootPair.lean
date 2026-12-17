import Langlands.Endoscopy.Nonstandard.CorootOrbit

/-! # Compatible chambers for the coroot matching in twisted descent -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u v w

/-- The two simple systems are positive for the same functional. A second
functional in the closed chamber cuts out the two Levi subsystems. Both
functionals are evaluated in the second rational cocharacter space. -/
def StandardCorootPair {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ) : Prop :=
  ∃ p q : B.YQ →ₗ[ℚ] ℚ,
    (∀ y ∈ A.coroots A.simple, 0 < p (ψ.push y) ∧ 0 ≤ q (ψ.push y)) ∧
    (∀ y ∈ B.coroots B.simple, 0 < p y ∧ 0 ≤ q y) ∧
    (∀ i, i ∈ M.first ↔ q (ψ.push (ratMap A.Y (A.datum.coroot i))) = 0) ∧
    (∀ i, i ∈ M.second ↔ q (ratMap B.Y (B.datum.coroot i)) = 0)

/-- Extract a positive equivariant simple coroot matching and finite orbit
labels, including the integral generation assertions for both Levis. -/
def StandardCorootMatchingStatement {A : BasedDatum.{u,v,w}} {B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ) : Prop :=
  StandardCorootPair M → ∃ Ω : Type u, Finite Ω ∧ Nonempty (SimpleCorootMatching M Ω)

end Langlands.Endoscopy.Weighted
