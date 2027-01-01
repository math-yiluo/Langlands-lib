import Langlands.Stabilization.Descent.DescentStrict

/-! # Translates inside the stabilizer of a twist cycle -/

noncomputable section
set_option autoImplicit false
open scoped Pointwise

namespace Langlands.Stabilization.Descent

open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentStrict

namespace DescentGeometry

variable {F : Type} [Field F] {G B : Pinned F} {i : Vertex B}

/-- Simple indices of the second diagram in the component of `i`. -/
def componentSet (i : Vertex B) : Set B.datum.I :=
  (fun j : Vertex B => j.val) '' component i

/-- All signed roots in that component, tested against its simple coroots. -/
def signedComponent (i : Vertex B) : Set B.datum.I :=
  {j | ∃ b ∈ component i, B.datum.datum.pairing j b.val ≠ 0}

/-- Orbit of the entire simple component under the subgroup fixing the cycle. -/
def copyOrbit (R : Reduction i) : Set (Set B.datum.I) :=
  letI := rootAction B
  MulAction.orbit (MulAction.stabilizer (Gal F) R.cycle) (componentSet i)

/-- Representatives of all distinct components in the relative orbit, with
both Cartan matrices in the original order of the vertices. -/
structure Copies (T : Triple G B) (R : Reduction i) where
  equiv : Fin R.copies ≃ ↥(copyOrbit R)
  σ : Fin R.copies → MulAction.stabilizer (Gal F) R.cycle
  image : ∀ d, (equiv d).val = (B.pin.galoisAction (σ d).val).indexEquiv '' componentSet i
  simple : ∀ d (j : component i),
    (B.pin.galoisAction (σ d).val).indexEquiv j.val.val ∈ B.datum.base.support
  distinct : Function.Injective (fun x : Fin R.copies × ↥(component i) =>
    (B.pin.galoisAction (σ x.1).val).indexEquiv x.2.val.val)
  scale : ∀ d (j : component i),
    T.b ((B.pin.galoisAction (σ d).val).indexEquiv j.val.val) = scales T i j
  second : ∀ d e (j k : component i),
    B.datum.datum.pairing ((B.pin.galoisAction (σ d).val).indexEquiv j.val.val)
      ((B.pin.galoisAction (σ e).val).indexEquiv k.val.val) =
        if d = e then B.datum.datum.pairing j.val.val k.val.val else 0
  first : ∀ d e (j k : component i),
    G.datum.datum.pairing (T.τ ((B.pin.galoisAction (σ d).val).indexEquiv j.val.val))
      (T.τ ((B.pin.galoisAction (σ e).val).indexEquiv k.val.val)) =
        if d = e then G.datum.datum.pairing (T.τ j.val.val) (T.τ k.val.val) else 0

/-- The translated index, still in the second diagram. -/
def Copies.index {T : Triple G B} {R : Reduction i} (C : Copies T R)
    (d : Fin R.copies) (j : component i) : B.datum.I :=
  (B.pin.galoisAction (C.σ d).val).indexEquiv j.val.val

end DescentGeometry

open DescentGeometry

/-- Relative multiplicity and the independence of the vertex used to name a component. -/
def DescentCopiesStatement : Prop :=
  ∀ {F : Type} [Field F] {G B : Pinned F} (T : Triple G B) (i : Vertex B),
    (∀ j ∈ component i, component j = component i ∧ signedComponent j = signedComponent i ∧
      fixer j = fixer i) ∧
    ∀ R : Reduction i, Nat.card ↥(copyOrbit R) = R.copies ∧ Nonempty (Copies T R)

end Langlands.Stabilization.Descent
