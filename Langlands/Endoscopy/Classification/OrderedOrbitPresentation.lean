import Langlands.Endoscopy.Classification.OrderedComponent
import Langlands.Endoscopy.Classification.AubertCompactCore

/-! # Measured ordered presentations from connected stabilizer measures -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open MeasureTheory QuotientIntegration PrincipalCuts PrincipalCuts.Counting SimultaneousTransfer
open scoped Classical
universe g
attribute [local instance high] LocalGroup.conjugation

variable {L G : LocalGroup.{g}} {H : OpenSubgroup L.X}

/-- The original quotient uses Haar measure of mass one on the compact part
of the stabilizer in the identity component. -/
def UnitStabilizers (R : L.ConjugacyRow) : Prop :=
  ∀ i, letI := (R.term i).space
       letI := (R.term i).borel
       let S := MulAction.stabilizer L.identity.toSubgroup (R.term i).x
       IsCompact (compactPart S) ∧
       ∃ (ds : Measure S) (_ : ds.IsHaarMeasure) (_ : ds.IsMulRightInvariant),
         ds (compactPart S) = 1 ∧ IsCompatible S (Cut.measure L L.identity) ds (R.term i).ν

/-- Compact elements of the ordinary centralizer lying in the identity component. -/
def centralCore (G : LocalGroup.{g}) (x : G.X) :
    Set ((TwistedSpace.ofAut (1 : MulAut G.X)).centralizer x) :=
  compactPart _ ∩ Subtype.val ⁻¹' (G.identity : Set G.X)

/-- Full centralizer measure with its connected scale retained. -/
def UnitCore (x : Orbit G 1) : Prop :=
  IsCompact (centralCore G x.point) ∧ x.measure.dh (centralCore G x.point) = 1

/-- The Haar hypotheses on the ordinary acting group and the centralizers
at the actual entries. -/
def UnimodularAt (G : LocalGroup.{g}) {ι : Type} (x : ι → G.X) : Prop :=
  G.haar.IsMulRightInvariant ∧ ∀ i,
    ∀ μ : Measure ((TwistedSpace.ofAut (1 : MulAut G.X)).centralizer (x i)),
      μ.IsHaarMeasure → μ.IsMulRightInvariant

/-- Realize the recorded point in the chosen group without any change to
the quotient in the original row. -/
def Measured.Presents {ι : G.X → L.X} {R : L.ConjugacyRow} (M : Measured G ι R)
    (x : Fin R.count → G.X) (d : Fin R.count → ℝ) : Prop :=
  ∀ i, (M.orbit i).point = x i ∧ (M.orbit i).discriminant = d i ∧ UnitCore (M.orbit i)

abbrev termPoint (R : L.ConjugacyRow) (i : Fin R.count) : L.X := (R.term i).x

/-- Simultaneous convention on the acting subgroup and on its actual cut Levi.
Both conclusions include quotient transport via `Measured.quotient`. -/
def OrbitPresentationStatement : Prop :=
  ∀ {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H),
    (∀ (_inc : L.identity.toSubgroup ≤ H.toSubgroup) (R : L.ConjugacyRow)
       (x : Fin R.count → H.toSubgroup) (d : Fin R.count → ℝ),
      (∀ i, (x i).val = (R.term i).x) → (∀ i, 0 < d i) →
      (H = L.identity ∨ (L.identity.toSubgroup.index = 2 ∧ ∀ i, (x i).val ∉ L.identity)) →
      UnitStabilizers R → UnimodularAt (L.acted H) x →
      ∃ M : Ambient H R, M.Presents x d) ∧
    (∀ (R : C.leviGroup.ConjugacyRow) (d : Fin (orbitCount C.leviGroup R) → ℝ),
      (∀ i, 0 < d i) →
      (H = L.identity ∨ (L.identity.toSubgroup.index = 2 ∧ ∀ i, (termPoint (L := C.leviGroup) R i).val.val ∉ L.identity)) →
      UnitStabilizers R → UnimodularAt C.leviGroup (termPoint (L := C.leviGroup) R) →
      ∃ M : OnLevi C R, M.Presents (termPoint (L := C.leviGroup) R) d)

end Langlands.Endoscopy.Classification.LocalGroup
