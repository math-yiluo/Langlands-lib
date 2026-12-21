import Langlands.Endoscopy.Classification.OrderedDescent
import Langlands.Analysis.Local.OpenHomQuotientHaar

/-! # Quotient normalization on the outer orthogonal component -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open MeasureTheory QuotientIntegration PrincipalCuts
universe g

attribute [local instance high] LocalGroup.conjugation

/-- The stabilizer measure in the connected orbital integral is the restriction
of the Haar measure on the ordinary centralizer. -/
def CalibratedRow {L G : LocalGroup.{g}} (ι : G.X → L.X) (j : L.identity.toSubgroup →* G.X)
    (R : L.ConjugacyRow) (A : Fin R.count → Orbit G 1) : Prop :=
  ∀ k,
    letI := (R.term k).space
    let T := TwistedSpace.ofAut (1 : MulAut G.X)
    let S := MulAction.stabilizer L.identity.toSubgroup (R.term k).x
    ι (A k).point = (R.term k).x ∧
    ∃ e : S →* T.centralizer (A k).point,
      (∀ h, (e h).val = j h.val) ∧
      ∃ (ds : Measure S) (_ : ds.IsHaarMeasure) (_ : ds.IsMulRightInvariant),
        (A k).measure.dh.comap e = ds ∧
        IsCompatible S (Cut.measure L L.identity) ds (R.term k).ν

/-- On either the open subgroup or its Levi, the index-two hypothesis and
outer support suffice for quotient transport with the prescribed orbits. -/
def OrderedComponentStatement : Prop :=
  (∀ {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (h : L.identity.toSubgroup ≤ H.toSubgroup)
      (R : L.ConjugacyRow) (A : Fin R.count → Orbit (L.acted H) 1),
    (H = L.identity ∨ (L.identity.toSubgroup.index = 2 ∧ ∀ k, (A k).point.val ∉ L.identity)) →
    CalibratedRow (G := L.acted H) H.toSubgroup.subtype (Subgroup.inclusion h) R A →
    ∃ M : Ambient H R, M.orbit = A) ∧
  (∀ {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
      (R : C.leviGroup.ConjugacyRow) (A : Fin (orbitCount C.leviGroup R) → Orbit C.leviGroup 1),
    (H = L.identity ∨ (L.identity.toSubgroup.index = 2 ∧
      ∀ k, (A k).point.val.val ∉ L.identity)) →
    CalibratedRow (L := C.leviGroup) (G := C.leviGroup) id C.leviGroup.identity.toSubgroup.subtype R A →
    ∃ M : OnLevi C R, M.orbit = A)

end Langlands.Endoscopy.Classification.LocalGroup
