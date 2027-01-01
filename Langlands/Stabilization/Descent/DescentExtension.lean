import Langlands.Stabilization.Descent.DescentBased

/-! # Extending the prescribed action to the stable centralizer -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic DescentBased

/-- The stable group is preserved by the based lifts. A locally constant
orbit action on the connected group with the prescribed torus restriction
extends uniquely by the original Galois action on the fixed ambient centre. -/
def DescentExtensionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {A : MW.Frame L} {D : TwistedInnerForm θ L}
    (p : MW.Parameter A D) (q : Geom L.group), A.T.Represents q p.val.mu →
    (∀ σ n, Lift p q σ n → ∀ i, move σ n i ∈ L.I q ↔ i ∈ L.I q) ∧
    ∀ α : Gal F →* MulAut (L.connectedPoints q),
    (∀ x, IsLocallyConstant fun σ => α σ x) →
    (∀ σ n, Lift p q σ n → ∀ x : L.connectedPoints q, x.val ∈ A.T.incl.range →
      (α σ x).val = move σ n x.val) →
    ∃! β : Gal F →* MulAut (L.I q),
      (∀ i, IsLocallyConstant fun σ => β σ i) ∧
      (∀ σ (i : L.I q) (x : L.connectedPoints q), i.val = x.val → (β σ i).val = (α σ x).val) ∧
      (∀ σ (i : L.I q), (∀ g, Commute i.val g) → (β σ i).val = σ • i.val) ∧
      ∀ σ n, Lift p q σ n → ∀ i : L.I q, i.val ∈ A.T.incl.range → (β σ i).val = move σ n i.val

end Langlands.Stabilization.Descent
