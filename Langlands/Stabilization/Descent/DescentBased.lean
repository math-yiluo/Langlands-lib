import Langlands.Stabilization.TwistedElliptic.MWParameters

/-! # Based lifts in descent from a positive parameter -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic

namespace DescentBased

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}

/-- A normalizer representative of the given Weyl value preserving the
induced chamber and transporting the chosen geometric point. -/
def Lift (p : MW.Parameter A D) (q : Geom L.group) (σ : Gal F) (n : Geom L.group) : Prop :=
  A.T.Carries A.T n (p.val.ω σ) ∧ A.Based n σ q (D.z σ * q)

/-- Galois transport followed by conjugation by the chosen lift. -/
def move (σ : Gal F) (n g : Geom L.group) : Geom L.group := n * (σ • g) * n⁻¹

end DescentBased

open DescentBased

/-- Torus action, transport of the connected centralizer and the obstruction
on lifting the parameter, without a rational point in the original space. -/
def DescentBasedStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L}
    (p : MW.Parameter A D) (q : Geom L.group), A.T.Represents q p.val.mu →
    (∃ n : Gal F → Geom L.group, IsLocallyConstant n ∧ ∀ σ, Lift p q σ (n σ)) ∧
    (∀ σ n, Lift p q σ n → ∀ g, move σ n g ∈ L.connectedPoints q ↔ g ∈ L.connectedPoints q) ∧
    (∀ n : Gal F → Geom L.group, (∀ σ, Lift p q σ (n σ)) → ∀ σ τ,
      defect n σ τ ∈ A.T.incl.range ∧ defect n σ τ * (defect D.u σ τ)⁻¹ ∈ L.I q) ∧
    ∃ ρ : Gal F →* MulAut A.T.incl.range,
      (∀ σ n, Lift p q σ n → ∀ t, (ρ σ t).val = move σ n t.val) ∧
      ∀ t, IsLocallyConstant fun σ => ρ σ t

end Langlands.Stabilization.Descent
