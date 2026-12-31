import Langlands.Stabilization.Local.RegularOrbit
import Langlands.Stabilization.Local.FiniteIsolation

/-! # Stable transfers in the finite expansion of MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.TransferredRows

open MixedDescent Descent Descent.StableCorrespondence
open Endoscopy.Weighted.OrbitalGerm Descent.GeometricCoefficients
open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicTwist.Stability Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances AdelicInduction
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : FiniteEpsilon.Family R V}

variable (X : RegularOrbit.Levi V)

/-- Index the proper transfers by individual classes in their fibres. The
extra position is used only for the maximal datum in the inner case. -/
abbrev Slot (O : X.B.Class) :=
  (Σ j, ↥(endoscopicClasses ((X.C.family X.i).term j).charts O)) ⊕ Unit

def weight (O : X.B.Class) : Slot X O → ℂ
  | .inl ⟨j, _⟩ => (Coefficient.mwCoefficient ((X.C.family X.i).term j).globalData : ℂ)
  | .inr _ => 1

/-- The individual stable coefficient applied after transfer and choice of
lift, or the identity contribution (zero outside the inner case). -/
def row (O : X.B.Class) : Slot X O → Dist X.B.ordinary
  | .inl ⟨j, P⟩ =>
    let k := X.C.child X.i j
    let e := (X.C.family X.i).term j
    e.transfer.dualMap ((X.C.input k.val).lift.val.dualMap (X.C.SA k P.val))
  | .inr _ => if h : X.B.X.QuasiSplitInner then X.C.SA ⟨X.i, h⟩ O else 0

variable {A : Infinity E}

/-- A finite list of localized rows, grouped by global class, datum and
stable class, before inserting the three scalar factors. -/
structure Coordinates (S : FiniteEpsilon.Family R V) (A : Infinity E)
    (X : RegularOrbit.Levi V) (T : FiniteEpsilon.Expansion S) where
  test : S.Target ⊗[ℂ] A.Target →ₗ[ℂ] X.B.ordinary.Q
  site : T.J → Σ O, Slot X O
  factor : T.J → ℂ
  arch : T.J → Module.Dual ℂ A.Target
  reads : ∀ O (a : Slot X O) (x : S.Target) (y : A.Target),
    row X O a (test (x ⊗ₜ[ℂ] y)) = ∑ j ∈ T.terms,
      if site j = ⟨O, a⟩ then factor j * FiniteEpsilon.Family.transfer (T.row j) x * arch j y else 0

namespace Coordinates
variable {X} {T : FiniteEpsilon.Expansion S} (P : Coordinates S A X T)

def Matches (g : A.Test) : Prop := ∀ j ∈ T.terms,
  T.a j = weight X (P.site j).1 (P.site j).2 * P.factor j * P.arch j (A.constants g) ∧
  T.b j = weight X (P.site j).1 (P.site j).2 * P.factor j * P.arch j (∑ v, A.change g v)

end Coordinates

def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (FinitePlace F)} (X : RegularOrbit.Levi V),
  (∀ O : X.B.Class, Finite (Slot X O) ∧
    X.C.AE X.i O = ∑ᶠ a : Slot X O, weight X O a • row X O a) ∧
  ∀ {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} {R : ProperLeviMap D E}
    {S : FiniteEpsilon.Family R V} {A : Infinity E} {T : FiniteEpsilon.Expansion S}
    (P : Coordinates S A X T) (f : S.Test) (g : A.Test) (t : X.B.ordinary.Q),
    P.Matches g → P.test (A.h (S := S) f g) = t →
    (∀ O, X.C.AE X.i O t = ∑ j ∈ T.terms, if (P.site j).1 = O then T.term f j else 0) ∧
    Function.support (fun O => X.C.AE X.i O t) ⊆ ↑(T.terms.image fun j => (P.site j).1) ∧
    (∑ᶠ O, X.C.AE X.i O t) = T.sum f

#check Coordinates
#check Statement

end Langlands.Stabilization.Local.TransferredRows
