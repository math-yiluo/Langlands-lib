import Langlands.Stabilization.Global.SimpleCoordinate
import Langlands.Endoscopy.SimultaneousTransfer.TargetGrading

/-! # Regular-point criteria for the restrictions at a simple coordinate -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {Y V : StableSpace F}

/-- A symmetry followed by a central translate and stable conjugacy.
The scalar combines the multiplier of the symmetry with the inverse
central character. -/
def Symmetries.Relates (B : Symmetries Y) (p q : Regular Y.φ) (a : ℂ) : Prop :=
  ∃ c ∈ B.members, ∃ (r : Regular Y.φ) (z : rationalPoints Y.E.C.toGrp),
    c.I.paired Y.E Y.E p r ∧ geometricConjugate Y.φ (Y.E.includeCenter z * r.val) q.val ∧
    ((Y.S.χ z)⁻¹ : ℂˣ).val * (c.C.weight p.val r.val : ℂ) = a

/-- Every pair symmetry is induced on the common regular locus by a
symmetry upstairs, with the same scalar. -/
def TargetLevi.InducedSymmetries (W : TargetLevi Y V) (B : Symmetries Y)
    (C : Symmetries V) : Prop :=
  ∀ c ∈ C.members, ∀ q : W.W.up.regular, ∃ p : W.W.up.regular,
    c.I.paired V.E V.E p.val q.val ∧
    B.Relates (W.W.up.ambient p) (W.W.up.ambient q) (c.C.weight p.val.val q.val.val : ℂ)

/-- For two occurrences the ambient points agree up to symmetry, with
multiplier given by central transport between the lower points. -/
def TargetLevi.SameOccurrence (W W' : TargetLevi Y V) (B : Symmetries Y) : Prop :=
  ∀ q : W.W.up.regular, ∃ (p : W'.W.up.regular) (z : rationalPoints V.E.C.toGrp),
    geometricConjugate V.φ (V.E.includeCenter z * p.val.val) q.val.val ∧
    B.Relates (W'.W.up.ambient p) (W.W.up.ambient q) ((V.S.χ z)⁻¹ : ℂˣ).val

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F)

/-- Give the lower space its common name when comparing two occurrences. -/
def atPair (e : Z.Ell) (s : Z.Relevant e) (i : Z.Plus) (h : Z.pair e s = i) :
    TargetLevi (Z.upper e) (Z.Y i) := h ▸ Z.targetLevi e s

/-- Hypotheses on regular points for a single elliptic coordinate.
The first is vacuous when there are no irrelevant restrictions. -/
structure SimpleGeometry (e : Z.Ell) : Prop where
  irrelevant : ∀ s, ∀ p : (Z.other e s).W.up.regular, ∃ a : ℂ, a ≠ 1 ∧
    (Z.sym (Z.top e)).Relates ((Z.other e s).W.up.ambient p) ((Z.other e s).W.up.ambient p) a
  same : ∀ s t (h : Z.pair e s = Z.pair e t),
    (Z.atPair e s (Z.pair e t) h).SameOccurrence (Z.targetLevi e t) (Z.sym (Z.top e))
  induced : ∀ s, (Z.targetLevi e s).InducedSymmetries (Z.sym (Z.top e)) (Z.sym (Z.pair e s))

end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Global
open Langlands.Endoscopy.SimultaneousTransfer

universe u w

/-- Descent of regular-point conditions to the single-coordinate
filtration on the stable quotient at a nonarchimedean place. -/
def SimpleLeviStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (Z : Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.{u,w} F)
    (laws : DescentLaws.{u}) (A : Z.Grading) (low : Z.LowerExists) (e : Z.Ell),
    A.TargetGeometry laws → Z.SimpleGeometry e → SimpleRestrictions (Z.layers laws A low) e

end Langlands.Stabilization.Global
