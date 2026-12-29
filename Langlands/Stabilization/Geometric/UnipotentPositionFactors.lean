import Langlands.Stabilization.Geometric.UnipotentProjectedFactors

/-! # Reading original test factors in the position fibres -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.CoefficientCase

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace Enlargement

variable (Y : A.Enlargement S) (L : Y.atLevel.LowerFamilies) (q : A.ζ.Part S)
    (e : Option Y.C.proper.reps.Index)

theorem fromLabel_image (d : ↥(Y.labelSet L q e)) :
    let a := Y.fromLabel L q e d
    Y.sourceImage L a.datum a.label = Y.sourceImage L e d.val := by
  have h := Y.fromLabel_spec L q e d
  have he := (Sigma.mk.inj (congrArg StableLeviLabel.coordinate h.2)).2
  suffices ∀ (a : Y.Parameter L q), a.datum = e → HEq a.label.val d.val.val →
      Y.sourceImage L a.datum a.label = Y.sourceImage L e d.val from this _ h.1 he
  intro a ha hd
  subst e
  rw [show a.label = d.val from Subtype.ext (eq_of_heq hd)]

end Enlargement

namespace StableLevel

variable {R : StableLevel A p S} {f : A.T.space} (T : R.ConstantTerms f)

/-- Use the original test for the full group and its constant term on a
proper Levi. -/
def ConstantTerms.testAt : ∀ i, (R.L.groupAt i).T.space := WithTop.recTopCoe f T.test

namespace Sources

variable (L : R.Sources) (hp : A.ζ.IsUnipotentPart A.V p)

include hp in
theorem indexFactor_parameter (a : L.Parameter) (h : (R.X.atLevi a.1).Coverage) :
    T.indexFactor (L.parameters.symm a) = h.original (T.testAt a.1)
      ((R.X.atLevi a.1).sourceImage (L.lowerAt a.1) a.2.datum a.2.label) := by
  have hu : (R.L.groupAt a.1).ζ.IsUnipotentPart S
      ((R.X.atLevi a.1).I.productE a.2.original a.2.added).1 := by
    rw [a.2.product]; exact R.partAt_unipotent a.1
  have hh := h.products.original_identity a.2.original a.2.added hu
  unfold Enlargement.Coverage.original
  rw [a.2.image,← a.2.product,h.restrict_product _ _ hu]
  obtain ⟨x,rfl⟩ := L.parameters.surjective a
  rw [Equiv.symm_apply_apply]
  rcases x with x | ⟨i,x⟩
  · have e : (R.X.full.parameter L.full x).original = (R.X.full.indexFactors x).1 :=
      congrArg Prod.fst (R.X.full.parameter_factors L.full x)
    change A.ζ.IsUnipotentPart A.V (R.X.full.parameter L.full x).original.1 at hh
    rw [e] at hh
    change T.indexFactor (.inl x) = ⟨A.setting,f,some (R.X.full.parameter L.full x).original⟩
    rw [e,ConstantTerms.indexFactor,ite_eq_left (hh.unique hp)]
  · have e : ((R.X.sub i).parameter (L.sub i) x).original = ((R.X.sub i).indexFactors x).1 :=
      congrArg Prod.fst ((R.X.sub i).parameter_factors (L.sub i) x)
    change (R.L.levi i).M.ζ.IsUnipotentPart (R.L.levi i).M.V
      ((R.X.sub i).parameter (L.sub i) x).original.1 at hh
    rw [e] at hh
    change T.indexFactor (.inr ⟨i,x⟩) = ⟨(R.L.levi i).M.setting,T.test i,
      some ((R.X.sub i).parameter (L.sub i) x).original⟩
    rw [e,ConstantTerms.indexFactor,ite_eq_left hh]

include hp in
theorem indexFactor_fibre (z : R.Position) (h : (R.X.atLevi z.1).Coverage) (d : L.Fibre z) :
    T.indexFactor (L.parameters.symm (L.fibreEquiv z d).val) =
      h.original (T.testAt z.1) ((R.X.atLevi z.1).sourceImage (L.lowerAt z.1) z.2 d.val) := by
  let Y := R.X.atLevi z.1
  let a := Y.fromLabel (L.lowerAt z.1) (R.partAt z.1) z.2 d
  refine (indexFactor_parameter T L hp ⟨z.1,a⟩ h).trans ?_
  exact congrArg (h.original (T.testAt z.1)) (Y.fromLabel_image _ _ _ d)

include hp in
theorem indexFactor_residual (i : WithTop R.L.Index) (h : (R.X.atLevi i).Coverage)
    (d : L.Fibre ⟨i,none⟩) :
    T.indexFactor (L.residualParameters.symm (L.residualFibreEquiv i d).val).val =
      h.original (T.testAt i) (some d.val.val) := by
  refine Eq.trans ?_ (indexFactor_fibre T L hp ⟨i,none⟩ h d)
  unfold residualFibreEquiv
  rw [Equiv.trans_apply]
  generalize L.fibreEquiv ⟨i,none⟩ d = x
  rcases x with ⟨⟨j,a⟩,e⟩
  obtain rfl : j = i := (Sigma.mk.inj e).1
  rfl

namespace ProductData

variable {L} {z : R.Position} (P : L.ProductData X z)

/-- The factor is defined even for a stable label missing from the
visible part of this position. -/
def factor (i : P.block.Index) : OriginalFactor F :=
  P.rows.original (T.testAt z.1) ((R.X.atLevi z.1).sourceImage (L.lowerAt z.1) z.2
    ⟨⟨P.part,i.val⟩,i.property.2⟩)

include hp in
theorem factor_selected (i : ↥P.visible) :
    T.indexFactor (L.parameters.symm (L.fibreEquiv z (P.matching.index i)).val) =
      P.factor T i.val :=
  indexFactor_fibre T L hp z P.rows (P.matching.index i)

theorem factor_invisible (i : P.block.Index) (hi : i ∉ P.visible) :
    (P.factor T i).Represents none := by
  let d : ↥(L.atPosition z).D.Δ := ⟨⟨P.part,i.val⟩,i.property.2⟩
  have he : (R.X.atLevi z.1).sourceImage (L.lowerAt z.1) z.2 d = none := by
    cases e : (R.X.atLevi z.1).sourceImage (L.lowerAt z.1) z.2 d with
    | none => rfl
    | some x => exact (hi (((R.X.atLevi z.1).visible_iff_image (L.lowerAt z.1) z.2
        P.transfer d).mpr ⟨x,e⟩)).elim
  unfold factor
  rw [he]
  exact .absent _ _

end ProductData
end Sources
end StableLevel

namespace IdentityAuxiliaries.Sources

variable {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {f : A.T.space}
    (T : H.Matched R K f) (L : H.Sources R K)

/-- At a flag the extended label is distinguished on its Levi. -/
def flagFactor : ∀ (z : H.FlagPosition R K) (h : FlagData X z), (flagBlock z h).Index → OriginalFactor F
  | .inl ⟨e,i⟩, h, j => h.rows.original ((T.aux e).testAt i) (some ⟨(K e).partAt i,j.val⟩)
  | .inr i, h, j => h.1.rows.original (T.base.testAt i) (some ⟨R.partAt i,j.val⟩)

theorem flagFactor_selected (hp : A.ζ.IsUnipotentPart A.V p) (z : H.FlagPosition R K)
    (h : FlagData X z) (j : (flagBlock z h).Index) :
    T.indexFactor (L.flagParameters.symm (L.flagFibreEquiv z ((L.flagMatching z h).index j)).val) =
      flagFactor T z h j := by
  rcases z with ⟨e,i⟩|i
  · exact StableLevel.Sources.indexFactor_residual (T.aux e) (L.aux e) (H.unipotent e) i h.rows
      ((h.matching (L.aux e)).index j)
  · exact StableLevel.Sources.indexFactor_residual T.base L.base hp i h.1.rows
      ((h.1.matching L.base).index j)

end IdentityAuxiliaries.Sources
end Langlands.Stabilization.Geometric.CoefficientCase
