import Langlands.Stabilization.Descent.DescentStrict
import Langlands.Stabilization.Descent.ParameterCoordinates
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsGalois

/-! # The two systems of roots at a descended parameter -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.DescentGeometry

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
  (P : A.Parameters) (p : Pair P.source) {G B : Pinned F} (T : Triple G B)

/-- Data in the common torus. `raw` is the image before adjustment to the
positive system at `p`. The two lifts have the same index in the second
diagram. In the first diagram the index is `T.τ j`. -/
structure Row (P : A.Parameters) (p : Pair P.source) {G B : Pinned F} (T : Triple G B) where
  chart : QuasiSplitChart F
  frame : MW.Frame chart
  inner : TwistedInnerForm A.X.twist chart
  model : PrenormParameters.Model frame inner
  source : P.source = model.coords
  raw : Pair P.source
  t : frame.T.Points
  s : Multiplicative (Adelic.X frame.T.R.Tsc) →* ℂˣ
  geom : frame.T.Geom
  base : geom.P.Base
  gal : DescentStrict.Gal F →* Equiv.Perm frame.T.OrbitRoot
  ambient : B.datum.I → frame.T.OrbitRoot
  partner : B.datum.I → frame.T.OrbitRoot

namespace Row

variable {P p T} (R : Row P p T)

/-- Transport a parameter through the coordinate identification. -/
def readPair (q : Pair P.source) : Pair R.model.coords := R.source ▸ q

abbrev pair := R.readPair p

def index : R.geom.J ≃ R.frame.T.OrbitRoot where
  toFun := R.geom.orbitOf
  invFun a := R.geom.idx a.toRoot
  left_inv := R.geom.idx_orbitOf
  right_inv := R.geom.orbitOf_idx

def twist : Equiv.Perm R.frame.T.OrbitRoot := (R.index.symm.trans R.geom.σ).trans R.index

def simple : Set R.frame.T.OrbitRoot := R.geom.orbitOf '' R.base.support

def cartan (a b : R.frame.T.OrbitRoot) : ℤ :=
  latticePairing (geometric R.frame.T.R.T) a.α (b.dual ≫ geomTorusMap R.frame.T.R.r)

def dualValue (a : R.frame.T.OrbitRoot) : ℂˣ := R.s (ofAdd a.toRoot.corootSum)

/-- Absolute lifts of the roots of the neutral twisted centralizer. -/
def first : Set R.frame.T.OrbitRoot := {a | a.active R.pair.mu}

/-- Absolute lifts of `R(s,t)` in the order of MW III.6.1. -/
def left : Set R.frame.T.OrbitRoot :=
  {a | a ∈ R.first ∧ R.dualValue a ^ a.toRoot.scale = 1}

/-- Absolute lifts of `R(t,s)` in the same order. -/
def right : Set R.frame.T.OrbitRoot :=
  {a | R.dualValue a = a.toRoot.sign ∧ value a.endoPair.1 R.pair.mu = 1}

def support (i : Vertex B) : Set R.frame.T.OrbitRoot :=
  {a | ∃ (j : component i) (n : ℤ), (R.twist ^ n) (R.ambient j.val.val) = a}

/-- The permutation of absolute roots uses the Weyl value before chamber
adjustment. Its action on a character is tested on the full geometric torus. -/
def Acts (σ : DescentStrict.Gal F) : Prop :=
  ∃ n, R.frame.T.Carries R.frame.T n ((R.readPair R.raw).omega σ).val ∧
    ∀ (x y : R.frame.T.Points), n * R.frame.T.incl x * n⁻¹ = R.frame.T.incl y →
      ∀ a, value (R.gal σ a).α y = value (R.geom.galOrbit σ a).α x

/-- The crossed cases pair a multipliable root with the root restricting
to its double, in either order. -/
def Matched (a b : R.frame.T.OrbitRoot) : Prop :=
  a = b ∨ (a.toRoot.Short ∧ b.toRoot.Long ∧
    b.toRoot.restricted = a.toRoot.restricted + a.toRoot.restricted) ∨
    (a.toRoot.Long ∧ b.toRoot.Short ∧
    a.toRoot.restricted = b.toRoot.restricted + b.toRoot.restricted)

/-- The geometric identities used in passing to simple components. -/
structure Realized : Prop where
  point : R.frame.T.conorm R.t = R.pair.mu
  raw_mu : R.raw.mu = p.mu
  adjustment : ∀ σ, p.omega σ * (R.raw.omega σ)⁻¹ ∈ P.source.central p.mu
  dimension : A.X.dimSC = Nat.card R.frame.T.OrbitRoot + Nat.card R.simple
  twist_root : ∀ a, (R.twist a).α = geomTorusMap R.frame.T.twistT.inv ≫ a.α
  twist_simple : ∀ a, R.twist a ∈ R.simple ↔ a ∈ R.simple
  gal_simple : ∀ σ a, R.geom.galOrbit σ a ∈ R.simple ↔ a ∈ R.simple
  action : ∀ σ, R.Acts σ
  commute : ∀ σ a, R.gal σ (R.twist a) = R.twist (R.gal σ a)
  gal_cartan : ∀ σ a b, R.cartan (R.gal σ a) (R.gal σ b) = R.cartan a b
  gal_first : ∀ σ a, R.gal σ a ∈ R.first ↔ a ∈ R.first
  active : ∀ j, R.ambient j ∈ R.first
  left_iff : ∀ a, a ∈ R.left ↔ ∃ j, ∃ n : ℤ, (R.twist ^ n) (R.ambient j) = a
  right_iff : ∀ a, a ∈ R.right ↔ ∃ j, ∃ n : ℤ, (R.twist ^ n) (R.partner j) = a
  left_inj : ∀ x y (n : ℤ), (R.twist ^ n) (R.ambient x) = R.ambient y → x = y
  right_inj : ∀ x y (n : ℤ), (R.twist ^ n) (R.partner x) = R.partner y → x = y
  matched : ∀ j, R.Matched (R.ambient j) (R.partner j)
  scale : ∀ j, T.b j = ((R.ambient j).toRoot.period : ℚ) * (R.partner j).toRoot.scale
  left_pairing : ∀ x y, G.datum.datum.pairing (T.τ x) (T.τ y) =
    latticePairing (geometric R.frame.T.Usc) (R.ambient x).prePair.1 (R.ambient y).prePair.2
  right_pairing : ∀ x y, B.datum.datum.pairing x y =
    latticePairing (geometric R.frame.T.coinv) (R.partner x).endoPair.1 (R.partner y).endoPair.2
  left_sum : ∀ x y, G.datum.datum.pairing (T.τ x) (T.τ y) =
    ((R.ambient y).toRoot.scale : ℤ) * ∑ r ∈ Finset.range (R.ambient y).toRoot.period,
      R.cartan (R.ambient x) ((R.twist ^ r) (R.ambient y))
  gal_left : ∀ σ j, ∃ n : ℤ, (R.twist ^ n) (R.ambient ((B.pin.galoisAction σ).indexEquiv j)) =
    R.gal σ (R.ambient j)
  gal_right : ∀ σ j, ∃ n : ℤ, (R.twist ^ n) (R.partner ((B.pin.galoisAction σ).indexEquiv j)) =
    R.gal σ (R.partner j)
  gal_match : ∀ σ j, T.τ ((B.pin.galoisAction σ).indexEquiv j) =
    (G.pin.galoisAction σ).indexEquiv (T.τ j)

end Row
end Langlands.Stabilization.Descent.DescentGeometry
