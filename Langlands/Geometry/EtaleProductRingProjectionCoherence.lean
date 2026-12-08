import Langlands.Geometry.EtaleProductRingProjectionTrace
import Langlands.Geometry.EtaleInverseImageScalarRestrictionComparison

/-! # The canonical inverse-image comparison for projection to a coefficient factor -/

noncomputable section

namespace Langlands.Geometry.EtaleProductRingProjection

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage EtalePullback EtaleTorsorTrace
open Langlands.Shimura.Coefficients

universe u wXA wYA wA wXB wYB wB

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ι : Type u} [DecidableEq ι] (R : ι → Type u) [∀ i, CommRing (R i)] (j : ι)
variable {X Y : Scheme.{u}} (f : Y ⟶ X)

local notation "A" => (∀ i, R i)
local notation "B" => R j
local notation "ev" => Pi.evalRingHom R j
local notation "Res[" Z "]" => sheafRestrictScalars ev Z
local notation "E[" Z "]" => sheafExtendScalars ev Z
local notation "restrA" => restriction f (ModuleCat A)
local notation "restrB" => restriction f (ModuleCat B)
local notation "e" => sheafExtendScalarsIsoCoextendScalars R j
local notation "unitExt" => sheafExtensionUnit ev
local notation "adjCoext" => sheafCoextendRestrictScalarsAdj R j

section Etale

variable [Etale f]

private theorem productRingProjection_unit (Z : Scheme.{u}) (F : ModuleSheaf Z A) :
    (unitExt Z).app F ≫ Res[Z].map ((e Z).hom.app F) = (adjCoext Z).unit.app F :=
  Adjunction.unit_leftAdjointUniq_hom_app (sheafExtendRestrictScalarsAdj ev Z) (adjCoext Z) F

private theorem restrictionFactorProjectionIso_unit (F : ModuleSheaf X A) :
    (restrA).map ((unitExt X).app F) ≫ Res[Y].map ((restrictionFactorProjectionIso R j f).hom.app F) =
      (unitExt Y).app ((restrA).obj F) := by
  have h : (restrA).map ((adjCoext X).unit.app F) = (adjCoext Y).unit.app ((restrA).obj F) := by
    apply Sheaf.hom_ext
    rfl
  simp only [restrictionFactorProjectionIso, Iso.trans_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom,
    NatTrans.comp_app, Iso.refl_hom, Category.id_comp, Iso.symm_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.map_comp]
  change (restrA).map ((unitExt X).app F) ≫
      (restrA).map (Res[X].map ((e X).hom.app F)) ≫ Res[Y].map ((e Y).inv.app ((restrA).obj F)) = _
  rw [← (restrA).map_comp_assoc, productRingProjection_unit, h,
    ← productRingProjection_unit R j Y ((restrA).obj F), Category.assoc, ← Res[Y].map_comp,
    Iso.hom_inv_id_app, Res[Y].map_id]
  exact Category.comp_id _

/-- The projection comparison on étale restrictions is the canonical
comparison for sheafified scalar extension. -/
theorem restrictionFactorProjectionIso_eq :
    restrictionFactorProjectionIso R j f = sheafExtendScalarsPullbackIso ev f := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  let k := sheafExtendScalarsPullbackIso ev f
  apply (cancel_epi (k.inv.app F)).mp
  apply ((sheafExtendRestrictScalarsAdj ev Y).homEquiv ((restrA).obj F) _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  change (unitExt Y).app ((restrA).obj F) ≫ (_ ≫ _) = (unitExt Y).app ((restrA).obj F) ≫ (_ ≫ _)
  have h := sheafExtensionUnit_pullback ev f F
  have h' : (unitExt Y).app ((restrA).obj F) ≫ Res[Y].map (k.inv.app F) =
      (restrA).map ((unitExt X).app F) := by
    rw [← h, Category.assoc, ← Res[Y].map_comp, Iso.hom_inv_id_app, Res[Y].map_id]
    exact Category.comp_id _
  rw [← Category.assoc, h', ← Category.assoc, h', restrictionFactorProjectionIso_unit, h]

/-- The comparison used for the cohomology and trace squares agrees with the
canonical geometric inverse-image comparison. -/
theorem inverseImageFactorProjectionIso_eq :
    inverseImageFactorProjectionIso R j f = inverseImageExtendScalarsIso ev f := by
  rw [inverseImageFactorProjectionIso, restrictionFactorProjectionIso_eq,
    ← inverseImageExtendScalarsEtaleIso_eq]
  apply Iso.ext
  apply NatTrans.ext
  funext F
  simp only [inverseImageExtendScalarsEtaleIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, Iso.symm_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← E[Y].map_comp, Iso.hom_inv_id_app, E[Y].map_id]
  exact Category.comp_id _

end Etale

variable {L : ℕᵒᵖ ⥤ ModuleSheaf X (∀ i, R i)} {M : ℕᵒᵖ ⥤ ModuleSheaf Y (∀ i, R i)}

/-- Scalar projection of a forward coefficient map of inverse systems. -/
def projectedPullbackCoefficient (α : L ⋙ inverseImage f A ⟶ M) :
    (L ⋙ E[X]) ⋙ inverseImage f B ⟶ M ⋙ E[Y] :=
  (Functor.associator L E[X] (inverseImage f B)).hom ≫
    Functor.whiskerLeft L (inverseImageExtendScalarsIso ev f).hom ≫
    (Functor.associator L (inverseImage f A) E[Y]).inv ≫ Functor.whiskerRight α E[Y]

omit [DecidableEq ι] in
@[simp]
theorem projectedPullbackCoefficient_app (α : L ⋙ inverseImage f A ⟶ M) (i : ℕᵒᵖ) :
    (projectedPullbackCoefficient R j f α).app i =
      (inverseImageExtendScalarsIso ev f).hom.app (L.obj i) ≫ E[Y].map (α.app i) := by
  simp only [projectedPullbackCoefficient, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp]

/-- Scalar projection of a reverse coefficient map of inverse systems. -/
def projectedTraceCoefficient (δ : M ⟶ L ⋙ inverseImage f A) :
    M ⋙ E[Y] ⟶ (L ⋙ E[X]) ⋙ inverseImage f B :=
  Functor.whiskerRight δ E[Y] ≫ (Functor.associator L (inverseImage f A) E[Y]).hom ≫
    Functor.whiskerLeft L (inverseImageExtendScalarsIso ev f).inv ≫
    (Functor.associator L E[X] (inverseImage f B)).inv

omit [DecidableEq ι] in
@[simp]
theorem projectedTraceCoefficient_app (δ : M ⟶ L ⋙ inverseImage f A) (i : ℕᵒᵖ) :
    (projectedTraceCoefficient R j f δ).app i =
      E[Y].map (δ.app i) ≫ (inverseImageExtendScalarsIso ev f).inv.app (L.obj i) := by
  simp only [projectedTraceCoefficient, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp, Category.comp_id]

section Pullback

open EtaleDerivedGlobalPullback

variable [Etale f] [HasDerivedCategory.{wXA} (ModuleSheaf X (∀ i, R i))]
  [HasDerivedCategory.{wYA} (ModuleSheaf Y (∀ i, R i))]
  [HasDerivedCategory.{wA} (ModuleCat.{u} (∀ i, R i))]
  [HasDerivedCategory.{wXB} (ModuleSheaf X (R j))]
  [HasDerivedCategory.{wYB} (ModuleSheaf Y (R j))]
  [HasDerivedCategory.{wB} (ModuleCat.{u} (R j))]

/-- The cohomology comparison intertwines étale pullback with the projected coefficient map. -/
theorem cohomologyFactorProjectionIso_projectedPullbackCoefficient
    (α : L ⋙ inverseImage f A ⟶ M) (i : ℕᵒᵖ) (q : ℕ) :
    (ModuleCat.extendScalars ev).map (cohomologyPullbackWithCoefficients f A q (α.app i)) ≫
        (cohomologyFactorProjectionIso R j Y q).hom.app (M.obj i) =
      (cohomologyFactorProjectionIso R j X q).hom.app (L.obj i) ≫
        cohomologyPullbackWithCoefficients f B q ((projectedPullbackCoefficient R j f α).app i) := by
  rw [cohomologyFactorProjectionIso_cohomologyPullbackWithCoefficients,
    projectedPullbackCoefficient_app, inverseImageFactorProjectionIso_eq]

end Pullback

/-- The cohomology comparison intertwines the torsor trace with the projected
reverse coefficient map. -/
theorem cohomologyFactorProjectionIso_projectedTraceCoefficient
    {Γ : Type u} [Group Γ] [Fintype Γ] (P : Action X.Etale Γ) (hP : IsFiniteGeometricTorsor X P)
    {M' : ℕᵒᵖ ⥤ ModuleSheaf P.V.left A} (δ : M' ⟶ L ⋙ inverseImage (proj P) A)
    (i : ℕᵒᵖ) (q : ℕ) :
    (ModuleCat.extendScalars ev).map (stageTrace P A hP q rfl (L.obj i) (δ.app i)) ≫
        (cohomologyFactorProjectionIso R j X q).hom.app (L.obj i) =
      (cohomologyFactorProjectionIso R j P.V.left q).hom.app (M'.obj i) ≫
        stageTrace P B hP q rfl (E[X].obj (L.obj i))
          ((projectedTraceCoefficient R j (proj P) δ).app i) := by
  rw [cohomologyFactorProjectionIso_stageTrace, projectedTraceCoefficient_app,
    inverseImageFactorProjectionIso_eq]

end Langlands.Geometry.EtaleProductRingProjection
