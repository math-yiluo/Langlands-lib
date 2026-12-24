import Langlands.Stabilization.Geometric.CoefficientInduction
import Langlands.Stabilization.Geometric.UnipotentSourceLabels
import Langlands.Stabilization.Geometric.UnipotentAuxiliaryParts

/-! # Unipotent source labels from simultaneous coefficient recursion -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {V : Finset (Place F)}
    {A B : CoefficientCase.{u,v,w,r} F}

/-- The setting before attaching the coefficient families. -/
def CoefficientCase.setting (A : CoefficientCase.{u,v,w,r} F) : GeometricSetting F :=
  ⟨A.G, A.Z, A.ζ, A.V, A.T, A.D⟩

namespace CoefficientSystem

variable (S : CoefficientSystem.{u,v,w,r} F)

/-- The simultaneous solution and its support and closure properties. -/
structure Resolved where
  b : ∀ i, S.Lower i
  solves : S.IsSolution b
  supported : ∀ i, S.Supported i (b i)
  closed : CoefficientCase.ClosedUnderAuxiliaries (Set.range fun i => S.problem i (b i))

def resolve (hind : CoefficientInductionStatement.{u,v,w,r}) (hs : S.Inputs) : S.Resolved := by
  obtain ⟨h, k⟩ := (hind S).2 hs
  let b := h.exists.choose
  have hb : S.IsSolution b := h.exists.choose_spec
  exact ⟨b, hb, (k b hb).1, (k b hb).2.1⟩

namespace Resolved

variable {S} (X : S.Resolved)

def cases : Set (CoefficientCase.{u,v,w,r} F) := Set.range fun i => S.problem i (X.b i)

theorem cases_eq (Y : S.Resolved) (hind : CoefficientInductionStatement.{u,v,w,r})
    (hs : S.Inputs) : X.cases = Y.cases := by
  have he := ((hind S).2 hs).1.unique X.solves Y.solves
  unfold cases
  rw [he]

theorem eq_of_setting (ha : A ∈ X.cases) (hb : B ∈ X.cases) (h : A.setting = B.setting) :
    A = B := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain rfl : i = j := Subtype.ext h
  rfl

theorem elliptic (ha : A ∈ X.cases) : A.C.EllipticInputs := by
  obtain ⟨i, rfl⟩ := ha
  exact (X.supported i).1

/-- Use the same system for the lower family at every proper representative. -/
def lowerFamilies (ha : A ∈ X.cases) : A.LowerFamilies where
  elliptic := X.elliptic ha
  C e := (X.closed A ha e).choose
  uses e := (X.closed A ha e).choose_spec.2

theorem auxiliary_mem (ha : A ∈ X.cases) (e : A.C.proper.reps.Index) :
    A.auxiliary e ((X.lowerFamilies ha).C e) ∈ X.cases :=
  (X.closed A ha e).choose_spec.1

theorem auxiliary_eq (i : ↥S.settings) (e : (S.transfers i).reps.Index) :
    (S.problem i (X.b i)).auxiliary e ((X.lowerFamilies ⟨i, rfl⟩).C e) =
      S.problem (S.next i e) (X.b (S.next i e)) :=
  X.eq_of_setting (X.auxiliary_mem ⟨i, rfl⟩ e) ⟨_, rfl⟩ rfl

variable [DecidableEq (Place F)] {p : A.ζ.Part A.V}

open CoefficientCase

/-- Membership of the enlarged group and each enlarged Levi in the
simultaneous system. -/
def AtLevel (R : StableLevel A p V) : Prop :=
  R.X.full.atLevel ∈ X.cases ∧ ∀ i, (R.X.sub i).atLevel ∈ X.cases

variable {L : OrbitalLevis A} (D : PlaceLevel L p V) (hi : UnipotentInductionStatement.{u,v,w,r})

def sources (hm : X.AtLevel (D.level hi)) : (D.level hi).Sources where
  full := X.lowerFamilies hm.1
  sub i := X.lowerFamilies (hm.2 i)
  traces := D.traces

theorem sourceLabel_mem (Y : A.Enlargement V) (hy : Y.atLevel ∈ X.cases)
    (ht : Y.HasHeckeTrace) {q : A.ζ.Part V} (x : Y.ProductSummand q) (hx : Y.StableSource x) :
    (Y.sourceLabel (X.lowerFamilies hy) ht x hx).B ∈ X.cases := by
  rcases x with ⟨a | j, _⟩
  · exact X.auxiliary_mem hy a.val.val.1.1
  · exact hy

theorem label_mem (hm : X.AtLevel (D.level hi)) (h : ∀ x, (D.level hi).Q.StableSource x)
    (x : (D.level hi).Q.Term) : ((X.sources D hi hm).label h x).B ∈ X.cases := by
  rcases x with x | ⟨i,x⟩
  · exact X.sourceLabel_mem _ hm.1 D.traces.1 x (h (.inl x))
  · exact X.sourceLabel_mem _ (hm.2 i) (D.traces.2 i) x (h (.inr ⟨i,x⟩))

end Resolved
end CoefficientSystem

end Langlands.Stabilization.Geometric
