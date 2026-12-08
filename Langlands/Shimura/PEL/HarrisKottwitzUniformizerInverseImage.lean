import Langlands.Geometry.EtalePowerReductionOperators
import Langlands.Geometry.EtaleInverseImageScalarCoherence
import Langlands.Shimura.PEL.HarrisKottwitzLambdaUniformizer

/-! # Inverse image of the Harris uniformizer reductions -/

noncomputable section

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor Opposite
open Langlands.Geometry EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage EtalePowerReduction
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

universe u v w

private def refinedPowerIso {R : Type w} [CommRing R] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear R C] (a : R) {L M : ℕᵒᵖ ⥤ C} (e : L ≅ M) :
    refinedPowerSystem a L ≅ refinedPowerSystem a M where
  hom := refinedPowerMap a e.hom
  inv := refinedPowerMap a e.inv
  hom_inv_id := by
    apply NatTrans.ext
    funext i
    apply (cancel_epi ((refinedPowerProjection a L).app i)).mp
    simp only [NatTrans.comp_app, NatTrans.id_app, refinedPowerMap_app_projection_assoc,
      refinedPowerMap_app_projection, Iso.hom_inv_id_app_assoc, Category.comp_id]
  inv_hom_id := by
    apply NatTrans.ext
    funext i
    apply (cancel_epi ((refinedPowerProjection a M).app i)).mp
    simp only [NatTrans.comp_app, NatTrans.id_app, refinedPowerMap_app_projection_assoc,
      refinedPowerMap_app_projection, Iso.inv_hom_id_app_assoc, Category.comp_id]

variable {K : Type} [Field K] [NumberField K] {p : FinitePlace ℚ}
variable (l : FinitePlacesAbove K p) {X Y : Scheme.{0}} (f : Y ⟶ X)

local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "ev" => Pi.evalRingHom (fun j : FinitePlacesAbove K p => CoefficientIntegers j.1) l
local notation "Proj[" Z "]" => sheafExtendScalars ev Z
local notation "I[" f "]" => inverseImage f Rcoeff
local notation "J[" f "]" => inverseImage f O

private theorem monotoneSucc : Monotone Nat.succ := fun _ _ h => Nat.succ_le_succ h

local notation "shift" => monotoneSucc.functor.op

variable (π : CoefficientIntegers l.1) (L : ℕᵒᵖ ⥤ ModuleSheaf X (HarrisCoefficientIntegers K p))

/-- Inverse image of the Harris uniformizer reductions agrees with
uniformizer reduction of the inverse-image system. -/
def cmHarrisUniformizerInverseImageIso :
    cmHarrisUniformizerReduction l π L ⋙ J[f] ≅ cmHarrisUniformizerReduction l π (L ⋙ I[f]) :=
  Functor.associator shift (refinedPowerSystem π (L ⋙ Proj[X])) J[f] ≪≫
    isoWhiskerLeft shift (refinedPowerInverseImageIso π f (L ⋙ Proj[X]) ≪≫
      refinedPowerIso π (Functor.associator L Proj[X] J[f] ≪≫
        isoWhiskerLeft L (inverseImageExtendScalarsIso ev f) ≪≫
        (Functor.associator L I[f] Proj[Y]).symm))

/-- This comparison identifies the two quotient maps from the projected
stage indexed by the same positive exponent. -/
theorem cmHarrisUniformizerInverseImageIso_projection (i : ℕᵒᵖ) :
    J[f].map ((refinedPowerProjection π (L ⋙ Proj[X])).app (op (i.unop + 1))) ≫
        (cmHarrisUniformizerInverseImageIso l f π L).hom.app i =
      (inverseImageExtendScalarsIso ev f).hom.app (L.obj (op (i.unop + 1))) ≫
        (refinedPowerProjection π ((L ⋙ I[f]) ⋙ Proj[Y])).app (op (i.unop + 1)) := by
  let k := op (i.unop + 1)
  let e := Functor.associator L Proj[X] J[f] ≪≫
    isoWhiskerLeft L (inverseImageExtendScalarsIso ev f) ≪≫
    (Functor.associator L I[f] Proj[Y]).symm
  have h : J[f].map ((refinedPowerProjection π (L ⋙ Proj[X])).app k) ≫
      (refinedPowerInverseImageIso π f (L ⋙ Proj[X])).hom.app k =
      (refinedPowerProjection π ((L ⋙ Proj[X]) ⋙ J[f])).app k :=
    map_projection_refinedPowerWhiskerIso_hom π (L ⋙ Proj[X]) π J[f]
      (fun i A => by rw [Functor.map_smul, J[f].map_id]) k
  change J[f].map ((refinedPowerProjection π (L ⋙ Proj[X])).app k) ≫
      (𝟙 _ ≫ (refinedPowerInverseImageIso π f (L ⋙ Proj[X])).hom.app k ≫
        (refinedPowerMap π e.hom).app k) = _
  rw [Category.id_comp, reassoc_of% h, refinedPowerMap_app_projection]
  simp only [e, Iso.trans_hom, NatTrans.comp_app, associator_hom_app, associator_inv_app,
    isoWhiskerLeft_hom, whiskerLeft_app, Iso.symm_hom, Category.id_comp, Category.comp_id]
  rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
