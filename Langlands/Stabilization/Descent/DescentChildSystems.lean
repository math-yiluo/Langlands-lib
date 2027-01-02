import Langlands.Stabilization.Descent.DescentRowAssembly
import Langlands.Stabilization.Descent.DescentRawTransport
import Langlands.Stabilization.Descent.DescentPinnedSystem
import Langlands.Stabilization.Descent.ParameterChambers

/-! # The endoscopic root system at the child parameter -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GroupScheme GeometricCoefficients StableParameters TwistedElliptic GeometricRoot
open DescentRefinement ParticularLift EndoscopicTorus

universe u

namespace DescentGeometry

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}
  {K : E.Torus} {p : Pair E.C} {y : K.Triple p}

/-- The sign test on all endoscopic roots, with no invariance imposed
on the chosen dual representative. -/
def endoscopicPairs {L : QuasiSplitChart F} (S : EndoscopicTorus L)
    (s : Multiplicative (Adelic.X S.R.Tsc) →* ℂˣ) : Pairs S.coinv :=
  OrbitRoot.endoPair '' {a : S.OrbitRoot | s (ofAdd a.toRoot.corootSum) = a.toRoot.sign}

/-- The untwisted child, its geometric maximal torus, and its parameter
change, before restricting to a particular child centralizer. -/
structure ChildChart {X Y : Triplet F} {C B : Coordinates F} (A : Framed X C) (D : Framed Y B)
    (f : Change B C) (s : Multiplicative (Adelic.X A.frame.T.R.Tsc) →* ℂˣ) where
  c : ConormChart A.frame.T D.frame.T.R.T
  ordinary : D.chart.twist = Iso.refl _
  roots : c.Realizes D.chart.quasiSplit.isConnectedReductive D.frame.T.R.t
    (endoscopicPairs A.frame.T s)
  z : PrenormParameters.centre D.frame
  change : ∀ x : A.frame.T.Target,
    A.read (f.torus (D.write (D.frame.T.conorm (c.w x * z.val)))) = x

namespace Site

variable (D : Site K p y)

/-- Compatibility with the actual pair map and chambers in the summand. -/
structure Child where
  raw : RawAlignment K y.1
  B : Framed (E.S.input (E.child (K.q y.1)).val).X (E.B (K.q y.1))
  chart : ChildChart D.A B raw.change D.s
  compare : PrenormParameters.Comparison B.model
  chambers : PrenormParameters.ChamberComparison compare
  same : HEq (E.H (E.child (K.q y.1)).val) chambers.H

namespace Child

variable {D} (Z : D.Child)

def epsilon : Z.B.frame.T.Points := Z.chart.c.w D.fold.m * Z.chart.z.val

/-- Read the ordinary neutral centralizer in the torus of the child. -/
def roots : Pairs Z.B.frame.T.R.T :=
  {r ∈ pairs Z.B.chart.quasiSplit.isConnectedReductive Z.B.frame.T.R.t | value r.1 Z.epsilon = 1}

end Child

def rightPairs : Pairs D.S.coinv := OrbitRoot.endoPair '' D.fold.right

/-- The full lattice action and an integral direction in the corrected
child chamber, read on the quotient torus of the parent. -/
structure Direction where
  action : DescentStrict.Gal F →* (Adelic.X D.S.coinv ≃ₗ[ℤ] Adelic.X D.S.coinv)
  height : Adelic.X D.S.coinv →ₗ[ℤ] ℤ
  invariant : Fold.Invariant D.rightPairs ⊤ action
  signs : Fold.PreservesSigns D.rightPairs action height
  stable : ∀ σ a, a ∈ D.fold.right → D.U.gal σ a ∈ D.fold.right
  transport : ∀ σ a, a ∈ D.fold.right → action σ a.endoPair.2 = (D.U.gal σ a).endoPair.2

end Site
end DescentGeometry

open DescentGeometry

/-- Compute the second system directly in the child chart. Its chamber
is preserved before adjustment by the parent centralizer. -/
def DescentChildSystemsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {E : Expansion.{u} F V}
    {K : E.Torus} {p : Pair E.C} {y : K.Triple p} (D : Site K p y) (Z : D.Child),
    Z.B.read y.2.val.mu = Z.B.frame.T.conorm Z.epsilon ∧
    (∀ r, r ∈ D.rightPairs ↔ (Z.chart.c.e.inv ≫ r.1, r.2 ≫ Z.chart.c.e.hom) ∈ Z.roots) ∧
    Nonempty D.Direction

end Langlands.Stabilization.Descent
