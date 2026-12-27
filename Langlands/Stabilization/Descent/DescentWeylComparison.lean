import Langlands.Stabilization.Descent.DescentPrimitive
import Langlands.Stabilization.Descent.DescentGauge

/-! # Changing the lifted cochain by a geometric torus cochain in MW VII.6.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy TwistedElliptic DescentGauge

universe u

namespace DescentGauge

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ}

/-- The independent centralizer torus `H` with the original lift of β.
Its equivariant map `push` to the ambient torus can have a kernel. -/
structure WeylData (R : Presentation D) (P : DescentPrimitive Γ) where
  H : Type u
  [groupH : CommGroup H]
  [actH : MulDistribMulAction Γ H]
  geometric : Subgroup H
  stable : ∀ (σ : Γ) h, h ∈ geometric → σ • h ∈ geometric
  push : H →* R.S
  equiv : ∀ (σ : Γ) h, push (σ • h) = σ • push h
  lift : Γ → H
  tor : H →* P.B
  inc : R.S →* P.A
  adjuster : Γ → H
  base : Γ → P.A
  square : ∀ h, P.j (tor h) = inc (push h)
  geo : ∀ h ∈ geometric, tor h ∈ P.geometric
  geoPush : ∀ h ∈ geometric, push h ∈ R.proj.ker
  geoAmbient : ∀ s ∈ R.proj.ker, inc s ∈ P.ambient.j.range
  correction : ∀ σ, adjuster σ ∈ geometric
  action : ∀ (σ : Γ) (h : H), let c := boundary Γ P.x σ
                              c * (σ • tor h) * c⁻¹ = tor (σ • h)

attribute [instance] WeylData.groupH WeylData.actH

variable {R : Presentation D} {P : DescentPrimitive Γ} (W : WeylData R P)

/-- The relative cocycle condition is imposed in `H` before pushforward.
The corrected lift enters the comparison of actions in (11). -/
def WeylData.Laws (V β : Γ → R.S) : Prop :=
  (∀ σ, W.push (W.lift σ) = β σ ∧ P.β σ = W.tor (W.adjuster σ * W.lift σ)) ∧
  (∀ σ τ, differential W.lift σ τ ∈ W.geometric) ∧
  (∀ σ, W.base σ = W.inc (V σ) * boundary Γ P.g σ ∧ W.base σ ∈ P.ambient.j.range) ∧
  (∀ σ, P.u σ = P.j (P.β σ) * boundary Γ P.g σ) ∧
  (∀ (σ : Γ) b, let c := P.j (boundary Γ P.x σ)
                P.u σ * (σ • P.j b) * (P.u σ)⁻¹ = c * P.j (σ • b) * c⁻¹)

end DescentGauge

/-- The adjusted product remains geometric, the torus differential is
geometric, and (11) gives the comparison of actions in (12). -/
def DescentWeylComparisonStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ}
    {R : Presentation D} {P : DescentPrimitive Γ} (W : WeylData R P)
    (V β A : Γ → R.S), W.Laws V β → P.Points →
    (∀ σ, A σ = β σ / V σ ∧ A σ ∈ R.proj.ker) →
    (∀ σ, P.u σ = P.j (W.tor (W.adjuster σ)) * W.inc (A σ) * W.base σ) ∧
    (∀ σ τ, differential (fun s => W.adjuster s * W.lift s) σ τ ∈ W.geometric ∧
      differential β σ τ ∈ R.proj.ker) ∧ P.Comparison

end Langlands.Stabilization.Descent
