import Langlands.Stabilization.Geometric.FullWeylTransport

/-! # The transfer row of a visible product index -/
noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock
open GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed
open RealizedTransfer.Level

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{0,0,0,0} F} {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace CoefficientCase.Enlargement.ProperLift

variable {Y : A.Enlargement S} {E : AuxiliaryTransfer Y.D}
    {L : CoefficientFamilies.{0,0,0,0} E.basis} (D : ProperLift Y E L)
    (ho : Y.Coverage) (m : Y.Measures) (hi : LinearIndependent ℂ (heckeOrbital Y.P m.inclusion))
    {p : E.character.Part S} (hp : E.character.IsUnipotentPart S p)

include ho hi in
theorem hasRow_iff_image (i : (auxiliaryCase E L).StableIndices p)
    (y : A.D.ΔE) (k : Y.I.Stable) (hd : E.image ⟨⟨p,i.val⟩,i.property.2⟩ = some (Y.I.productE y k))
    (w : A.Z.unramifiedClasses A.V S →₀ ℂ) :
    D.HasRow hp i w ↔ Y.I.transferRow k = w := by
  cases D with
  | level d =>
    let a := d.target.present d.coverage d.tensor d.quasi hp i
    have h : AddedRow d.P d.J a.added (d.I.transferRow k) := by
      intro t ht
      have he := (Realizes.properPairs d.dimension d.auxiliaryDimension d.principal d.I d.J d.coverage
        d.tensor hp i m hi d.realizes d.localTransfer d.surj d.rowsV d.rowsW d.inclusion
        d.toralV d.toralW ho).values y k hd t ht
      exact he.symm.trans (d.I.transfer_law k t.1)
    change AddedRow d.P d.J a.added w ↔ d.I.transferRow k = w
    exact ⟨h.unique d.localTransfer m.inclusion d.inclusion hi,fun hw => hw ▸ h⟩

end CoefficientCase.Enlargement.ProperLift

namespace CoefficientCase.StableLevel

variable {p : A.ζ.Part A.V} {R : StableLevel A p S}

namespace Sources

variable {L : R.Sources} {z : R.Position} (P : L.ProductData X z)

namespace ProductData

variable (i : ↥P.visible)

theorem image_present : ∃ x, P.image i.val = some x :=
  ((R.X.atLevi z.1).visible_iff_image (L.lowerAt z.1) z.2 P.transfer
    ⟨⟨P.part,i.val.val⟩,i.val.property.2⟩).mp i.property

def visibleImage : {x : (R.X.atLevi z.1).D.ΔE // (R.L.groupAt z.1).ζ.IsUnipotentPart S x.1} :=
  ⟨(P.image_present i).choose,
    (R.X.atLevi z.1).identity_of_sourceImage (L.lowerAt z.1) P.toral z.2
      ⟨⟨P.part,i.val.val⟩,i.val.property.2⟩ P.identity _ (P.image_present i).choose_spec⟩

abbrev visibleParts := P.rows.projectIdentity (P.visibleImage i)

theorem image_parts : P.image i.val = some ((R.X.atLevi z.1).I.productE
    (P.visibleParts i).1.val (P.visibleParts i).2) :=
  (P.image_present i).choose_spec.trans (congrArg some (P.rows.projectIdentity_spec (P.visibleImage i)).symm)

theorem parts_unique (y : (R.L.groupAt z.1).D.ΔE) (k : (R.X.atLevi z.1).I.Stable)
    (h : P.image i.val = some ((R.X.atLevi z.1).I.productE y k)) :
    (P.visibleParts i).1.val = y ∧ (P.visibleParts i).2 = k :=
  P.rows.projectIdentity_of_product (P.visibleImage i) y k
    (Option.some.inj (h.symm.trans (P.image_present i).choose_spec))

theorem visible_row_ne : (R.X.atLevi z.1).I.transferRow (P.visibleParts i).2 ≠ 0 := by
  obtain ⟨g,hg⟩ := P.rows.products.stable_ne_zero P.rows.independent (P.visibleParts i).1.val
    (P.visibleParts i).2
  intro hz
  apply hg
  rw [(R.X.atLevi z.1).I.transfer_law,hz]
  simp

end ProductData

namespace ProductLift

variable (T : L.ProductLift z) (m : (R.X.atLevi z.1).Measures)
    (hi : LinearIndependent ℂ (heckeOrbital (R.X.atLevi z.1).P m.inclusion))

include hi in
theorem hasRow_iff_image (i : P.block.Index) (y : (R.L.groupAt z.1).D.ΔE)
    (k : (R.X.atLevi z.1).I.Stable) (hd : P.image i = some ((R.X.atLevi z.1).I.productE y k))
    (w : R.boundedAt z.1 →₀ ℂ) : T.HasRow P i w ↔ (R.X.atLevi z.1).I.transferRow k = w := by
  cases T with
  | @direct j hs =>
    let a := (R.X.atLevi j).present P.rows hs P.quasi P.identity i
    have he : (R.X.atLevi j).I.productE a.original.val a.added = (R.X.atLevi j).I.productE y k :=
      (a.rows.projectStable_spec a.stable a.d).trans (Option.some.inj hd)
    have hk : a.added = k := (Prod.mk.inj (show (a.original.val,a.added) = (y,k) from
      (R.X.atLevi j).I.productE_injective he)).2
    change (R.X.atLevi j).I.transferRow a.added = w ↔ _
    rw [hk]
  | proper D => exact D.hasRow_iff_image P.rows m hi P.identity i y k hd w

include hi in
theorem hasRow_iff_visible (i : ↥P.visible) (w : R.boundedAt z.1 →₀ ℂ) :
    T.HasRow P i.val w ↔ (R.X.atLevi z.1).I.transferRow (P.visibleParts i).2 = w :=
  T.hasRow_iff_image P m hi i.val _ _ (P.image_parts i) w

end ProductLift
end Sources

namespace LeviLists.Original.Comparison.Normalization.ProductLevels

variable {q : FinitePlace F}
    {H : A.IdentityAuxiliaries p} {K : ∀ e, StableLevel (H.aux e) (H.q e) S}
    {L : H.Sources R K} {Y : R.LeviLists} {G : Y.Original}
    {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X}
    (D : ProductLevels N J) (z : C.family.LeviPositions)

theorem row_iff (i : ↥(product N J z).visible) (w : R.boundedAt (N.positions.levi z).1 →₀ ℂ) :
    (D.lift z).HasRow (product N J z) i.val w ↔
      (R.X.atLevi (N.positions.levi z).1).I.transferRow ((product N J z).visibleParts i).2 = w :=
  let j := (N.positions.levi z).1
  let m := D.levels.measures j
  (D.lift z).hasRow_iff_visible (product N J z) m
    (m.independent D.families (D.members.groupAt j) D.measure) i w

theorem row_iff_factors {U : UnramifiedLeviSplitting.{0,0,0}} {V : Finset U.Place}
    (i : ↥(product N J z).visible) (l : U.endoClasses V)
    (e : U.classes V ≃ R.boundedAt (N.positions.levi z).1) :
    (D.lift z).HasRow (product N J z) i.val ((U.transferVector l).embDomain e.toEmbedding) ↔
      ∀ k, U.transferFactor V l k =
        (R.X.atLevi (N.positions.levi z).1).I.transferRow ((product N J z).visibleParts i).2 (e k) := by
  rw [D.row_iff z i]
  constructor
  · intro h k
    rw [h]
    exact (Finsupp.embDomain_apply_self e.toEmbedding (U.transferVector l) k).symm
  · intro h
    ext t
    obtain ⟨k,rfl⟩ := e.surjective t
    exact (h k).symm.trans (Finsupp.embDomain_apply_self e.toEmbedding (U.transferVector l) k).symm

namespace Changes

variable {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    {D} (Z : D.Changes ht hs) (b : G.Classes)
    (i : ↥(product N J (reference (C := C) b)).visible) (T : (C.row b).list.Generators)

local notation "baseAt" => reference (C := C)

/-- The proper and distinguished cases require the same comparison of
the individual transfer factors at the projected added index. -/
def Coordinate.of_factors
    (l : (C.row b).J.model.Y.endoClasses (C.row b).J.places)
    (e : (C.row b).J.model.Y.classes (C.row b).J.places ≃ R.boundedAt (C.relative b).base.1)
    (hf : ∀ k, (C.row b).J.model.Y.transferFactor _ l k =
      (R.X.atLevi (C.relative b).base.1).I.transferRow
        ((product N J (baseAt b)).visibleParts i).2 (e k))
    (ho : ∀ k, (C.row b).J.model.Y.weighted (C.row b).J.model.top (C.row b).J.places k =
      R.orbitalAt (C.relative b).base.1 (e k))
    (hu : T.Transport l)
    (hg : ∀ (g : (C.row b).ι.Classes) w, Z.pullbacks.FlagComparison ⟨⟨b,g⟩,w⟩ i.val
      ((C.row b).J.targetEntry ((C.row b).list.representative g) l)) :
    Z.Coordinate b i T where
  label := l
  classes := e
  row := (D.row_iff_factors (baseAt b) i l e).mpr hf
  orbital := ho
  transport := hu
  flags := hg

theorem Coordinate.nonzero (a : Z.Coordinate b i T) : (C.row b).J.model.Y.transferVector a.label ≠ 0 := by
  intro he
  apply (product N J (baseAt b)).visible_row_ne i
  have h := (D.row_iff (baseAt b) i _).mp a.row
  rw [h,he]
  simp

end Changes
end LeviLists.Original.Comparison.Normalization.ProductLevels
end CoefficientCase.StableLevel
end Langlands.Stabilization.Geometric
