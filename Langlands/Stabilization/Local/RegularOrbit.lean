import Langlands.Stabilization.Local.MixedSplitting
import Langlands.Stabilization.Descent.ClassFiniteness

/-! # Rational classes in one proper Levi orbit of MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.RegularOrbit

open MixedDescent
open Descent Descent.StableCorrespondence Descent.GeometricCoefficients
open Endoscopy.Weighted.OrbitalGerm

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicTwist.Stability
open Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family Langlands.Stabilization.Local.Archimedean WeightedReal
open scoped Endoscopy.SimultaneousTransfer.PointInstances AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

/-- A proper Levi coefficient system and the two weighted forms evaluated
at the ambient test, in the same measure coordinates. -/
structure Levi (V : Finset (FinitePlace F)) where
  C : GeometricCoefficients.System.{0} F (places V)
  i : C.I
  I : Dist (C.input i).ordinary →ₗ[ℂ] ℂ
  IE : Dist (C.input i).ordinary →ₗ[ℂ] ℂ

namespace Levi
variable {A : Infinity E} (X : Levi V)

abbrev B := X.C.input X.i
abbrev Orbit := ↥(Set.range (rationalOrbit (A := X.B.X.space) (V := places V)))
abbrev Form := Dist X.B.ordinary →ₗ[ℂ] ℂ

def ordinary (O : X.B.Class) : ℂ := X.I (X.B.invariant O)

def endoscopic (O : X.B.Class) : ℂ := X.IE (X.C.AE X.i O)

def unweighted (t : X.B.ordinary.Q) (O : X.B.Class) : ℂ := X.B.invariant O t

def total (w : LeviWeylOrbit) (r : X.B.Class → ℂ) : ℂ :=
  w.total (fun _ => ∑ᶠ O, r O)

/-- The geometric inputs at a proper Levi. -/
structure Proper : Prop where
  levels : X.B.GoodLevels
  invariants : Nonempty X.B.Invariants
  support : X.B.InvariantSupport
  compact : ∃ K : Set X.B.Product, IsCompact K ∧ ∀ O, X.ordinary O ≠ 0 → X.B.Crosses O K
  transfer : ∀ O, X.C.AE X.i O = X.B.invariant O

/-- The coefficient is a linear combination of the indicated rows on each
rational class reached by a global point integral outside the chosen places. -/
def Rows (p : X.B.Point → Dist X.B.ordinary → Prop) : Prop :=
  ∀ (q : X.Orbit) (a : X.B.Point), X.B.Projects a q.val → X.B.IntegralOutside a →
    X.B.coeff q ∈ Submodule.span ℂ {z | p a z}

def Removed (S : Family R V) (f : S.Test) : Prop :=
  X.Rows fun _ z => (X.I z = 0 ∧ X.IE z = 0) ∨
    ∃ T : MixedSplitting.Expansion V, T.Removed S f ∧
      X.I z = T.invariant ∧ X.IE z = T.endoscopic

/-- The selected Levi and the test coordinate realizing the epsilon tensor
on the orbital rows of the coefficients. -/
def Selected (S : Family R V) (A : Infinity E) (ev : A.Forms)
    (f : S.Test) (g : A.Test) (t : X.B.ordinary.Q) : Prop :=
  X.B.G = M ∧ HEq X.B.X.twist E.theta.asIso ∧
  X.Rows fun a z => (X.I z = 0 ∧ X.IE z = 0 ∧ z t = 0) ∨
    ∃ (c : MixedDescent.Class S A) (T : MixedSplitting.Expansion V),
      HEq a.val c.fin.point.val ∧ T.Selected f g c ∧ X.I z = T.invariant ∧
      X.IE z = T.endoscopic ∧ z t = c.orbital ev (A.h (S := S) f g)

end Levi

structure Inputs : Prop where
  splitting : MixedSplitting.Statement
  localResults : MixedSplitting.Inputs
  rational : RationalSplittingStatement.{0}
  finite : ClassFinitenessStatement

/-- The class sums and the Weyl coefficient at one proper Levi. -/
def Statement : Prop :=
  Inputs → ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V) (A : Infinity E),
    FiniteDescent.Realized S → A.Links → (∃! ev, A.Evaluates ev) ∧
    ∀ ev, A.Evaluates ev → ∀ (f : S.Test), Applicable S f → ∀ (g : A.Test)
      (X : Levi V) (w : LeviWeylOrbit), X.Proper →
      Function.HasFiniteSupport X.ordinary ∧ FiniteDescent.scalar w ≠ 0 ∧
      (X.Removed S f → (∀ O, X.ordinary O = X.endoscopic O) ∧
        X.total w X.ordinary = X.total w X.endoscopic) ∧
      ∀ t, X.Selected S A ev f g t → Function.HasFiniteSupport X.endoscopic →
        (∀ O, X.ordinary O - X.endoscopic O = -X.unweighted t O) ∧
        Function.HasFiniteSupport (X.unweighted t) ∧
        X.total w X.ordinary - X.total w X.endoscopic =
          FiniteDescent.scalar w * ∑ᶠ O, X.unweighted t O

#check Levi.Selected
#check Statement

end Langlands.Stabilization.Local.RegularOrbit
