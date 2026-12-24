import Langlands.Stabilization.Descent.StableParameters
import Langlands.Stabilization.Descent.ClassSupport

/-! # Geometric coefficients indexed by global stable parameters -/

noncomputable section

open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global StableCorrespondence StableParameters
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Input

variable (A : Input F V)

/-- Global rational twisted conjugacy class of a semisimple point. -/
def globalOrbit (a : A.Point) : Set A.Point :=
  {b | ∃ g, (rationalTwist A.X.twist).conj g a.val = b.val}

abbrev GlobalClass := ↥(Set.range A.globalOrbit)
abbrev LocalClass := ↥(Set.range (rationalOrbit (A := A.X.space) (V := V)))

/-- Parameter coordinates, the stable class injections of VII.1.2 and VII.1.4,
and the invariant coefficients of VI.2.3 on global rational classes. -/
structure Parameters where
  source : Coordinates F
  target : ∀ v : V, Coordinates (Geometric.AtPlace F v.val)
  restriction : ∀ v, Change source (target v)
  isRestriction : ∀ v, (restriction v).IsRestriction
  chi : ↥A.X.space.Class ↪ Stab source
  localChi : ∀ v : V, ↥(atCompletion A.X.space v.val).Class ↪ Stab (target v)
  stableClass : A.GlobalClass → ↥A.X.space.Class
  stableClass_eq : ∀ a : A.Point,
    (stableClass ⟨A.globalOrbit a, Set.mem_range_self a⟩).val = A.X.space.orbit a
  atV : A.GlobalClass → A.LocalClass
  projects : ∀ a : A.Point, A.Projects a (atV ⟨A.globalOrbit a, Set.mem_range_self a⟩).val
  coeff : A.GlobalClass → Dist A.ordinary

namespace Parameters

variable {A} (P : A.Parameters)

abbrev Param := Stab P.source
abbrev ProductParam := ∀ v : V, Stab (P.target v)

def loc (x : P.Param) : P.ProductParam := fun v => (P.restriction v).onStab x

def chiV (O : A.Class) : P.ProductParam := fun v => P.localChi v (O v)

def label (C : A.GlobalClass) : P.Param := P.chi (P.stableClass C)

/-- VII.1.9. The fibre is empty when the parameter has no rational class. -/
def invariant (x : P.Param) : Dist A.ordinary :=
  ∑ᶠ C ∈ {C | P.label C = x}, P.coeff C

end Parameters

end Input

namespace Term

variable {A B : Input F V} {D : A.X.Datum}

/-- The common dual transfer and coefficient in VI.5 and VII.1. -/
def weightedMap (e : Term A B D) : Dist B.ordinary →ₗ[ℂ] Dist A.ordinary :=
  (Coefficient.mwCoefficient e.globalData : ℂ) • e.transfer.dualMap.comp B.lift.val.dualMap

end Term

namespace System

variable (S : System.{u} F V)

/-- VII.1.7 changes for the endoscopic terms of the same system as in VI.5. -/
structure Parameters where
  data : ∀ i, (S.input i).Parameters
  norm : ∀ i (j : (S.family i).J),
    Change (data (S.child i j).val).source (data i).source
  endoscopic : ∀ i j, (norm i j).IsEndoscopic
  localNorm : ∀ i (j : (S.family i).J) (v : V),
    Change ((data (S.child i j).val).target v) ((data i).target v)
  localEndoscopic : ∀ i j v, (localNorm i j v).IsEndoscopic

namespace Parameters

variable {S} (P : S.Parameters)

abbrev Values (i : S.I) := (P.data i).Param → Dist (S.input i).ordinary

def normV (i : S.I) (j : (S.family i).J)
    (x : (P.data (S.child i j).val).ProductParam) : (P.data i).ProductParam :=
  fun v => (P.localNorm i j v).onStab (x v)

/-- First sum over the parameter fibre of VII.1.7(1), then apply transfer. -/
def term (i : S.I) (j : (S.family i).J) (d : P.Values (S.child i j).val) : P.Values i :=
  fun x => ((S.family i).term j).weightedMap (∑ᶠ y ∈ {y | (P.norm i j).onStab y = x}, d y)

def transferred (i : S.I) (d : ∀ j, P.Values (S.child i j).val) : P.Values i :=
  fun x => ∑ j, P.term i j (d j) x

/-- VII.1.10(2), by recursion on the dimension of the simply connected cover. -/
def SA : ∀ i : S.Inner, P.Values i.val :=
  (measure S.rank).wf.fix fun i rec =>
    (P.data i.val).invariant - P.transferred i.val fun j =>
      rec (S.child i.val j) (((S.family i.val).term j).smaller i.property)

/-- VII.1.10(3) with the principal datum as in the following remark. -/
def AE (i : S.I) : P.Values i :=
  P.transferred i (fun j => P.SA (S.child i j)) +
    if h : (S.input i).X.QuasiSplitInner then P.SA ⟨i, h⟩ else 0

end Parameters

end System

end Langlands.Stabilization.Descent.GeometricCoefficients
