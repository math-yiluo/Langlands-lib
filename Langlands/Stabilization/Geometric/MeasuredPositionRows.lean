import Langlands.Stabilization.Geometric.MeasuredAddedTransfers
import Langlands.Stabilization.Geometric.UnipotentPositionFactors
import Langlands.Stabilization.Geometric.UnipotentBlockPositions

/-! # Measurements on visible product fibres -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {M : UnramifiedLeviSplitting.{0,0,0}} {W : Finset M.Place}
    {C : CoefficientSystem.{0,0,0,0} F} {X : C.Resolved}

namespace StableLevel

variable (R : StableLevel A p S)

/-- The ordinary integral before restricting to the support of a row. -/
def orbitalAt : ∀ i, (R.L.groupAt i).Z.unramifiedClasses (R.L.groupAt i).V S → ℂ :=
  WithTop.recTopCoe (R.X.full.P.unramifiedOrbital R.X.unit) R.X.r

/-- The same bijection compares the measured row and the ordinary integral. -/
def MeasuresPosition (m : M.Levi) (l : M.endoClasses W) (i : WithTop R.L.Index)
    (d : Option (R.X.atLevi i).D.ΔE) : Prop :=
  ∃ e : M.classes W ≃ (R.L.groupAt i).Z.unramifiedClasses (R.L.groupAt i).V S,
    (R.X.atLevi i).MeasuresImage d l e ∧ ∀ k, M.weighted m W k = R.orbitalAt i (e k)

def MeasuresIndex (m : M.Levi) (l : M.endoClasses W) (x : R.SourceIndex) : Prop :=
  ∃ e : M.classes W ≃ (R.indexRow x).classes, R.MeasuredAt l x e ∧
    ∀ k, M.weighted m W k = (R.indexRow x).orbital (e k)

namespace Sources

variable {R} (L : R.Sources) {m : M.Levi} {l : M.endoClasses W}

theorem measures_parameter (a : L.Parameter)
    (h : R.MeasuresPosition m l a.1
      ((R.X.atLevi a.1).sourceImage (L.lowerAt a.1) a.2.datum a.2.label)) :
    R.MeasuresIndex m l (L.parameters.symm a) := by
  obtain ⟨e,hd,ho⟩ := h
  have ht := hd a.2.original a.2.added (by rw [a.2.product,a.2.image])
  obtain ⟨x,rfl⟩ := L.parameters.surjective a
  rw [Equiv.symm_apply_apply]
  rcases x with x | ⟨i,x⟩
  · have he := congrArg Prod.snd (R.X.full.parameter_factors L.full x)
    change Nonempty (R.X.full.MeasuredTransfer (R.X.full.parameter L.full x).added l e) at ht
    rw [show (R.X.full.parameter L.full x).added = _ from he] at ht
    exact ⟨e,ht,ho⟩
  · have he := congrArg Prod.snd ((R.X.sub i).parameter_factors (L.sub i) x)
    change Nonempty ((R.X.sub i).MeasuredTransfer ((R.X.sub i).parameter (L.sub i) x).added l e) at ht
    rw [show ((R.X.sub i).parameter (L.sub i) x).added = _ from he] at ht
    exact ⟨e,ht,ho⟩

theorem measures_fibre (z : R.Position) (d : L.Fibre z)
    (h : R.MeasuresPosition m l z.1
      ((R.X.atLevi z.1).sourceImage (L.lowerAt z.1) z.2 d.val)) :
    R.MeasuresIndex m l (L.parameters.symm (L.fibreEquiv z d).val) := by
  let Y := R.X.atLevi z.1
  let a := Y.fromLabel (L.lowerAt z.1) (R.partAt z.1) z.2 d
  apply L.measures_parameter ⟨z.1,a⟩
  change R.MeasuresPosition m l z.1 (Y.sourceImage (L.lowerAt z.1) a.datum a.label)
  rwa [Y.fromLabel_image _ _ _ d]

/-- This condition can be checked on the actual stable label, even before
restricting the label set to the visible part. -/
def ProductData.Measured {L : R.Sources} {z : R.Position} (P : L.ProductData X z)
    (m : M.Levi) (l : M.endoClasses W) (j : P.block.Index) : Prop :=
  R.MeasuresPosition m l z.1 ((R.X.atLevi z.1).sourceImage (L.lowerAt z.1) z.2
    ⟨⟨P.part,j.val⟩,j.property.2⟩)

end Sources
end StableLevel

namespace IdentityAuxiliaries.OrbitPositions.Blocks

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {D : H.OrbitPositions R K} (B : D.Blocks L X)

theorem measures_product {m : M.Levi} {l : M.endoClasses W} (b : D.E.Class)
    (i : ↥(B.refData b).visible) (w : D.E.Product b)
    (h : (B.product ⟨b,w.2⟩).Measured m l ((B.levi ⟨b,w.2⟩).matching.index i.val)) :
    R.MeasuresIndex m l (B.selection.geometry.product ⟨⟨b,i⟩,w⟩) := by
  let z : D.E.LeviPositions := ⟨b,w.2⟩
  let j : ↥(B.product z).visible := ⟨(B.levi z).matching.index i.val,(B.visibility z _).mp i.property⟩
  exact L.base.measures_fibre (D.levi z) ((B.product z).matching.index j) h

end IdentityAuxiliaries.OrbitPositions.Blocks
end Langlands.Stabilization.Geometric.CoefficientCase
