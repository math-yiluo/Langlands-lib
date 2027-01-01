import Langlands.Stabilization.Geometric.WeylProductLevels

/-! # Visibility of product lifts and the exceptional zero row -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

namespace Langlands.Stabilization.Geometric.CoefficientCase

open GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F}

namespace Enlargement.ProperLift

variable {W : Finset (Place F)} {Y : A.Enlargement W} {E : AuxiliaryTransfer Y.D}
    {L : CoefficientFamilies.{0,0,0,0} E.basis} (D : ProperLift Y E L)

/-- The projection to the original places has no extended image. -/
def OriginalAbsent {p : E.character.Part W} (hp : E.character.IsUnipotentPart W p)
    (i : (auxiliaryCase E L).StableIndices p) : Prop := by
  cases D with
  | level d => exact d.R.image (d.target.present d.coverage d.tensor d.quasi hp i).original = none

variable (ho : Y.Coverage) (m : Y.Measures)
    (hi : LinearIndependent ℂ (heckeOrbital Y.P m.inclusion))
    {p : E.character.Part W} (hp : E.character.IsUnipotentPart W p)
    (i : (auxiliaryCase E L).StableIndices p)

theorem extra_iff_image :
    i ∈ ((D.rows ho m hi hp).family 0).extra ↔
      E.image ⟨⟨p,i.val⟩,i.property.2⟩ ≠ none ∨ D.OriginalAbsent hp i := by
  cases D with
  | level d =>
    have him := d.realizes.image_ne_iff d.localTransfer m.inclusion d.inclusion hi d.surj
      d.rowsV d.rowsW d.dimension d.auxiliaryDimension d.principal d.toralV d.toralW d.I d.J
      ho d.coverage d.tensor ⟨⟨⟨_,i.val⟩,i.property.2⟩,hp⟩
    refine (d.realizes.properRows_extra d.localTransfer d.surj d.rowsV d.rowsW m.inclusion
      d.inclusion hi d.dimension d.auxiliaryDimension d.principal d.toralV d.toralW d.I d.J
      ho d.coverage d.tensor hp i).trans ?_
    constructor
    · intro h
      by_cases ha : d.R.image (d.target.present d.coverage d.tensor d.quasi hp i).original = none
      · exact .inr ha
      exact .inl (him.mpr ⟨ha,h ha⟩)
    · rintro (h|h) _ ha
      · exact (him.mp h).2
      · exact False.elim (ha h)

theorem not_extra_iff :
    i ∉ ((D.rows ho m hi hp).family 0).extra ↔
      ¬ D.OriginalAbsent hp i ∧ D.HasRow hp i 0 := by
  cases D with
  | level d =>
    refine (not_congr (d.realizes.properRows_extra d.localTransfer d.surj d.rowsV d.rowsW m.inclusion
      d.inclusion hi d.dimension d.auxiliaryDimension d.principal d.toralV d.toralW d.I d.J
      ho d.coverage d.tensor hp i)).trans ?_
    refine not_imp.trans ?_
    refine and_congr Iff.rfl ?_
    constructor
    · intro h t ht
      simp only [Finsupp.sum_zero_index]
      exact not_ne_iff.mp fun hn => h ⟨t,ht,hn⟩
    · rintro h ⟨t,ht,hn⟩
      exact hn (by rw [h t ht]; simp)

end Enlargement.ProperLift

namespace StableLevel.Sources.ProductLift

variable {p : A.ζ.Part A.V} {S : Finset (Place F)} {R : StableLevel A p S}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {L : R.Sources} {z : R.Position} (T : L.ProductLift z) (P : L.ProductData X z)

/-- Absence on the original factor is possible only for proper lifts. -/
def OriginalAbsent (i : P.block.Index) : Prop := by
  cases T with
  | direct => exact False
  | proper D => exact D.OriginalAbsent P.identity i

variable (m : (R.X.atLevi z.1).Measures)
    (hi : LinearIndependent ℂ (heckeOrbital (R.X.atLevi z.1).P m.inclusion))
    (i : P.block.Index)

theorem extra_iff_visible :
    i ∈ ((T.rows P m hi).family 0).extra ↔ i ∈ P.visible ∨ T.OriginalAbsent P i := by
  have he : i ∈ P.visible ↔ P.image i ≠ none :=
    ((R.X.atLevi z.1).visible_iff_image (L.lowerAt z.1) z.2 P.transfer
      ⟨⟨P.part,i.val⟩,i.property.2⟩).trans Option.ne_none_iff_exists'.symm
  rw [he]
  cases T with
  | direct => exact iff_of_true (Set.mem_univ _) (.inl (Option.some_ne_none _))
  | proper D => exact D.extra_iff_image P.rows m hi P.identity i

theorem not_extra_iff :
    i ∉ ((T.rows P m hi).family 0).extra ↔ ¬ T.OriginalAbsent P i ∧ T.HasRow P i 0 := by
  cases T with
  | @direct j hs =>
    constructor
    · exact fun h => False.elim (h (Set.mem_univ _))
    · rintro ⟨_,h⟩
      let a := (R.X.atLevi j).present P.rows hs P.quasi P.identity i
      obtain ⟨g,hg⟩ := P.rows.products.stable_ne_zero P.rows.independent a.original.val a.added
      change (R.X.atLevi j).I.transferRow a.added = 0 at h
      exact False.elim (hg (by rw [(R.X.atLevi j).I.transfer_law,h]; simp))
  | proper D => exact D.not_extra_iff P.rows m hi P.identity i

include m hi in
theorem row_eq_zero (hv : i ∉ P.visible) (ha : ¬ T.OriginalAbsent P i)
    {w : R.boundedAt z.1 →₀ ℂ} (h : T.HasRow P i w) : w = 0 := by
  by_contra hn
  exact ((T.extra_iff_visible P m hi i).mp (T.extra P m hi i hn h)).elim hv ha

end StableLevel.Sources.ProductLift
end Langlands.Stabilization.Geometric.CoefficientCase
