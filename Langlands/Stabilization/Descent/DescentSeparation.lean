import Langlands.Stabilization.Descent.DescentFibreSums
import Langlands.Stabilization.Descent.DescentMaximal

/-! # Separating the distinguished term of VII.9.7 on the given tests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

namespace Langlands.Stabilization.Descent

open Langlands.Global StableParameters DescentRefinement DescentMarking DescentCorrection DescentIndividual
open Endoscopy.Nonstandard Nonstandard Nonstandard.Local DescentMaximal
open scoped Classical

universe u v w r

namespace DescentSeparation

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {G B : Pinned F} {T : Triple G B} {U : Ordinary.{u} G V} {W : Ordinary.{u} B V}
  {L : Auxiliary U W} {M : Presentations.{u}}

/-- Identify the remainder with the complement of one triple, before any
projection to the ordinary data or specialization of the tests. -/
structure Diagram (Y : Remainder L M) where
  P : L.parameters.Places
  D : L.parameters.Centralizers
  H : ∀ i, Chambers (L.parameters.data i).source
  K : (Expansion.mk L.system L.parameters P D L.index H).Torus
  p : Pair L.coords
  z₀ : K.Triple p
  other : Y.J ≃ {z : K.Triple p // z ≠ z₀}

namespace Diagram

variable {Y : Remainder L M} (A : Diagram Y)

abbrev E : Expansion.{u} F V := ⟨L.system, L.parameters, A.P, A.D, L.index, A.H⟩

def orderW (z : A.K.Triple A.p) : ℕ :=
  Nat.card ((A.E.B (A.K.q z.1)).central z.2.val.mu)

structure Counts : Prop where
  pair : A.p ∈ (A.H L.index).fibre L.z
  central : L.coords.central A.p.mu = ⊤
  continuous : ∀ i, ContinuousWeyl (L.parameters.data i).source
  finite : A.E.FiniteClasses L.z
  maximal : A.orderW A.z₀ = Nat.card (L.coords.central A.p.mu)
  remaining : ∀ j, A.orderW (A.other j).val = Y.weight j

/-- At the selected triple the two cover calculations use the actual tests.
Only the complement requires rows from the family of presentations. -/
def Compared {R : Presentation.{u} T V} {Z : Auxiliary R.U R.W} {Y : Remainder Z M}
    (A : Diagram Y) : Prop :=
  ∀ t : Z.Test, ∃ C : DescentComparison.Data.{u,v,w,r} A.K A.p,
    let f := (Z.system.input Z.index).ordinary.classOf t
    C.Geometry ∧ Arithmetic C f ∧ (C.Y.C : ℂ) = (Z.constant : ℂ) ∧
    DescentSummand.Tests R C A.z₀ f (Z.first t) (Z.second t) ∧
    ∀ j, let z := (A.other j).val
         let a := Y.row t j
         Covering C f (C.π z) z a ∧
           ∃ B : Product C.Y (C.π z) a, B.Laws (fun x => C.rows (C.π z) x ⟨z, rfl⟩)

end Diagram
end DescentSeparation

open DescentSeparation

/-- Compute the two totals with the same actual remainder. The invariant formula
holds directly. The endoscopic formula is equivalent to identifying the reciprocal
expansion at this single parameter. -/
def DescentSeparationStatement : Prop :=
  DescentFibreSums.Inputs.{u,v,w,r} → DescentFibreSumsStatement.{u,v,w,r} →
  DescentScalarStatement.{u,v,w,u} → DescentSummandStatement.{u,v,w,r,u} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {G B : Pinned F} {T : Triple G B} {M : Presentations.{u}}
    (R : Presentation.{u} T V) (L : Auxiliary R.U R.W) (Y : Remainder L M)
    (A : Diagram Y), A.Counts → Diagram.Compared.{u,v,w,r} (R := R) A →
    ∀ h : Y.Strict,
      (Y.smaller h).invariant (A.H L.index) R.D R.C ∧
      ((Y.smaller h).endoscopic (A.H L.index) R.D R.E ↔
        L.parameters.AE L.index L.z =
          DescentReciprocal.expansion L.parameters A.P A.D L.index L.z)

end Langlands.Stabilization.Descent
