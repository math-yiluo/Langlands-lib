import Langlands.Stabilization.Descent.ParticularAlignment

/-! # Absolute components and the Galois action with Weyl correction -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.DescentGeometry

open GroupScheme GeometricCoefficients TwistedElliptic GeometricRoot PrenormParameters

variable {F : Type} [Field F] [NumberField F] {X : Triplet F} {h : Host X} {p : h.Pinning}
  {L : QuasiSplitChart F} {A : MW.Frame L} {D : TwistedInnerForm X.twist L}
  {M : Model A D} {Q : A.T.Geom} {b : Q.P.Base}

namespace Alignment

/-- Read an absolute root in the embedding and root coordinates of the given host. -/
def label (c : Alignment p M Q b) : A.T.OrbitRoot ≃ (h.E →ₐ[F] AlgebraicClosure F) × h.pin.rootIndex :=
  let e : Q.J ≃ A.T.OrbitRoot := ⟨Q.orbitOf, fun a => Q.idx a.toRoot, Q.idx_orbitOf, Q.orbitOf_idx⟩
  (e.symm.trans c.index.symm).trans p.index

/-- The absolute pairing uses the image of the lifted coroot in the framed torus. -/
def cartan (a d : A.T.OrbitRoot) : ℤ :=
  latticePairing (geometric A.T.R.T) a.α (d.dual ≫ geomTorusMap A.T.R.r)

/-- Identification of factors and of the action on their field labels. -/
structure Factors (c : Alignment p M Q b) : Prop where
  simple : ∀ a, a ∈ Q.orbitOf '' b.support ↔ (c.label a).2 ∈ h.pin.base.support
  pairing : ∀ a d, cartan (A := A) a d = if (c.label a).1 = (c.label d).1 then
    h.pin.rootDatum.pairing (c.label a).2 (c.label d).2 else 0
  component : ∀ a d, (c.label a).1 = (c.label d).1 ↔
    Relation.ReflTransGen (fun r s => cartan (A := A) r s ≠ 0) a d
  twist : ∀ j, c.label (Q.orbitOf (Q.σ j)) =
    ((c.label (Q.orbitOf j)).1, h.θ.indexEquiv (c.label (Q.orbitOf j)).2)
  action : ∀ (σ : Gal F) (g : Equiv.Perm A.T.OrbitRoot) (n : Geom L.group)
      (w : MulAut A.T.Target), A.T.Carries A.T n w →
    (∀ x y : A.T.Points, n * A.T.incl x * n⁻¹ = A.T.incl y →
      ∀ a, value (g a).α y = value (Q.galOrbit σ a).α x) →
    ∀ a, (c.label (g a)).1 = σ.toAlgHom.comp (c.label a).1

end Alignment

/-- Absolute connected components are the embedding fibres, also for the action
obtained by correcting the Galois action by a normalizer representative. -/
def ParticularFactorsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : Triplet F} {h : Host X} {p : h.Pinning}
    {L : QuasiSplitChart F} {A : MW.Frame L} {D : TwistedInnerForm X.twist L}
    {M : Model A D} {Q : A.T.Geom} {b : Q.P.Base} (c : Alignment p M Q b),
    p.Compatible → c.Factors

end Langlands.Stabilization.Descent.DescentGeometry
