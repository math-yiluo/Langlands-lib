import Langlands.Stabilization.Descent.DescentIdentity
import Langlands.Stabilization.Descent.DescentAssembly

/-! # Removing the sum over endoscopic indices in VII.8.2 -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global DescentIdentity
open scoped Classical

universe u v w

namespace DescentIdentity.Expansion

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (E : Expansion F V)

abbrev Weyl := (E.params.data E.i).source.W

/-- The outer group of the datum, trivial for the principal term. -/
def Outer : E.Index → Type
  | .inl j => (E.family.datum j).datum.Out
  | .inr _ => Unit

instance outerGroup (j : E.Index) : Group (E.Outer j) := by
  cases j <;> unfold Outer <;> infer_instance

/-- Relative Tamagawa number in the global coefficient data, with the
normalization one for the simply connected principal term. -/
def tau : E.Index → ℚ
  | .inl j => (E.family.term j).globalData.H.tau
  | .inr _ => 1

/-- The ordinary coefficient comparison and the simply connected
Tamagawa number for every listed datum. -/
def Ordinary : Prop :=
  ∀ j, let data := (E.family.term j).globalData
       Coefficient.mwCoefficient data = Coefficient.kottwitzCoefficient data ∧ data.G.tau = 1

end DescentIdentity.Expansion

namespace DescentAssembly.Family

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {P : DescentPlaces F} {R : Finset P.D.Y} (Y : Family P V R)

/-- The forgetful map from torus classes to ordinary data at one rational
representative. Its fibres are Weyl orbits. The stabilizer maps onto the
outer group with kernel indexed by the endoscopic Weyl group. -/
structure Forget (d : R) (E : Expansion F V) where
  [act : MulAction E.Weyl (Y.Indices d)]
  q : Y.Indices d → E.Index
  onto : Function.Surjective q
  orbit : ∀ h, MulAction.orbit E.Weyl h = {k | q k = q h}
  outer : ∀ h, MulAction.stabilizer E.Weyl h →* E.Outer (q h)
  surj : ∀ h, Function.Surjective (outer h)
  kernel : ∀ h, Nonempty ((outer h).ker ≃ (Y.o h.val).weyl)
  measure : ∀ h, (Y.o h.val).τ = (E.tau (q h) : ℝ)

end DescentAssembly.Family

/-- The orbit count, expansion by the endoscopic unipotent coefficient,
and consequence of ordinary stabilization for `X` in VII.8.2. -/
def DescentEliminationStatement : Prop :=
  DescentIdentityStatement.{w} →
  ∀ {F : Type} [Field F] [NumberField F] {P : DescentPlaces F} {V : Finset (Place F)}
    {R : Finset P.D.Y} (Y : DescentAssembly.Family.{u,v} P V R) (d : R)
    (E : Expansion.{w} F V) (L : Y.Forget d E),
    (∀ h : Y.Indices d, Nat.card {k // L.q k = L.q h} * Nat.card (Y.o h.val).weyl *
      Nat.card (E.Outer (L.q h)) = Nat.card E.Weyl) ∧
    (E.Ordinary → ∀ (W : Finset (Place F)) (a : Y.U W d) (f : E.input.ordinary.Q),
      (∀ h : Y.Indices d, (Y.o h.val).unipotent (Y.test W d a h) = E.transfer (L.q h) f) →
      Y.X W d a = (Nat.card E.Weyl : ℂ) * E.endoscopic f ∧
      (E.endoscopic = E.invariant → Y.X W d a = (Nat.card E.Weyl : ℂ) * E.invariant f))

end Langlands.Stabilization.Descent
