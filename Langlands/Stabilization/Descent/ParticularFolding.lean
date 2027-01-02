import Langlands.Stabilization.Descent.DescentCycles
import Langlands.Stabilization.Descent.ParticularFactors

/-! # Identification of the simple factor in the saturated case -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.DescentGeometry

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound DescentRank DescentStrict

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
  {W : Row P p T} {i : Vertex B} {h : Host A.X} {q : h.Pinning}

/-- The actual component and its field inside the geometric pinning of the host. -/
structure HostComponent (c : Alignment q W.model W.geom W.base) (D : Cycle W i) where
  emb : h.E →ₐ[F] AlgebraicClosure F
  roots : ∀ a, a ∈ D.factor ↔ (c.label a).1 = emb
  field_stabilizer : ∀ σ : DescentStrict.Gal F, σ ∈ fixer i ↔ ∀ y, σ (emb y) = emb y
  fixed_field : ∀ z : AlgebraicClosure F,
    (∀ σ : DescentStrict.Gal F, σ ∈ fixer i → σ z = z) ↔ ∃ y, emb y = z
  index : ↥D.factor ≃ h.pin.rootIndex
  index_eq : ∀ a : D.factor, c.label a.val = (emb, index a)
  turn : ∀ a : D.factor, index (D.turn a) = h.θ.indexEquiv (index a)
  base : ↥D.base ≃ ↥h.pin.base.support
  label : ∀ a : D.base, c.label a.val = (emb, (base a).val)
  pairing : ∀ a d : D.base,
    W.cartan a.val d.val = h.pin.rootDatum.pairing (base a).val (base d).val
  twist : ∀ a : D.base, (base (D.simple a)).val = h.θ.indexEquiv (base a).val
  order : orderOf D.simple = orderOf h.θ.indexEquiv
  presentation : HasShape (fun a d : h.pin.base.support => h.pin.rootDatum.pairing a.val d.val)
    (orderOf h.θ.indexEquiv) D.R.host

/-- At saturation the folding comes from the particular host on the very row
whose source coordinates have full centre. -/
def ParticularFoldingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (W : Row P p T) (i : Vertex B) (D : Cycle W i) (k : Kind),
    W.Realized → D.Valid → A.X.Particular → D.R.Saturated k A.X.dimSC →
    Folding A.X D.R.host ∧ FullCentre P.source ∧
      ∀ h : Host A.X, ∃ q : h.Pinning, q.Compatible ∧
        ∃ c : Alignment q W.model W.geom W.base, Nonempty (HostComponent c D)

end Langlands.Stabilization.Descent.DescentGeometry
