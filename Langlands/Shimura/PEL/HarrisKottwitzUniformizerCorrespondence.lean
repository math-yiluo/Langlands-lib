import Langlands.Geometry.EtaleInverseImageScalarSquare
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerInverseImage

/-! # Correspondence coefficient maps on the Harris uniformizer reductions -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor Opposite
open Langlands.Geometry EtaleCohomologyAction EtaleDerivedSections EtaleInverseImage
  EtaleProductRingProjection
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [NumberField K] {p : FinitePlace ℚ}
variable (l : FinitePlacesAbove K p) {X Y : Scheme.{0}}
variable (π : CoefficientIntegers l.1)
variable {L M : ℕᵒᵖ ⥤ ModuleSheaf X (HarrisCoefficientIntegers K p)}

local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "factors" => fun j : FinitePlacesAbove K p => CoefficientIntegers j.1
local notation "ev" => Pi.evalRingHom factors l
local notation "E[" Z "]" => sheafExtendScalars ev Z
local notation "I[" f "]" => inverseImage f Rcoeff
local notation "J[" f "]" => inverseImage f O
local notation "U[" L "]" => cmHarrisUniformizerReduction l π L
local notation "shift" => (show Monotone Nat.succ from fun _ _ h => Nat.succ_le_succ h).functor.op
local notation "pos[" i "]" => op ((i).unop + 1)

/-- The projection from the original projected stage to its intermediate
quotient at the same positive index. -/
def cmHarrisUniformizerProjection (L : ℕᵒᵖ ⥤ ModuleSheaf X Rcoeff) (i : ℕᵒᵖ) :
    (L ⋙ E[X]).obj pos[i] ⟶ U[L].obj i :=
  (refinedPowerProjection π (L ⋙ E[X])).app pos[i]

instance cmHarrisUniformizerProjection_epi (L : ℕᵒᵖ ⥤ ModuleSheaf X Rcoeff) (i : ℕᵒᵖ) :
    Epi (cmHarrisUniformizerProjection l π L i) :=
  inferInstanceAs (Epi ((refinedPowerProjection π (L ⋙ E[X])).app pos[i]))

/-- A coefficient transition induces a map on the positive uniformizer reductions. -/
def cmHarrisUniformizerMap (α : L ⟶ M) : U[L] ⟶ U[M] :=
  Functor.whiskerLeft shift (refinedPowerMap π (Functor.whiskerRight α E[X]))

@[reassoc]
theorem projection_cmHarrisUniformizerMap (α : L ⟶ M) (i : ℕᵒᵖ) :
    cmHarrisUniformizerProjection l π L i ≫ (cmHarrisUniformizerMap l π α).app i =
      E[X].map (α.app pos[i]) ≫ cmHarrisUniformizerProjection l π M i :=
  refinedPowerMap_app_projection π (Functor.whiskerRight α E[X]) pos[i]

@[reassoc]
theorem projection_uniformizerInverseImageIso (f : Y ⟶ X)
    (L : ℕᵒᵖ ⥤ ModuleSheaf X Rcoeff) (i : ℕᵒᵖ) :
    J[f].map (cmHarrisUniformizerProjection l π L i) ≫
        (cmHarrisUniformizerInverseImageIso l f π L).hom.app i =
      (inverseImageExtendScalarsIso ev f).hom.app (L.obj pos[i]) ≫
        cmHarrisUniformizerProjection l π (L ⋙ I[f]) i :=
  cmHarrisUniformizerInverseImageIso_projection l f π L i

@[reassoc]
theorem projection_uniformizerInverseImageIso_inv (f : Y ⟶ X)
    (L : ℕᵒᵖ ⥤ ModuleSheaf X Rcoeff) (i : ℕᵒᵖ) :
    cmHarrisUniformizerProjection l π (L ⋙ I[f]) i ≫
        (cmHarrisUniformizerInverseImageIso l f π L).inv.app i =
      (inverseImageExtendScalarsIso ev f).inv.app (L.obj pos[i]) ≫
        J[f].map (cmHarrisUniformizerProjection l π L i) := by
  apply (cancel_mono ((cmHarrisUniformizerInverseImageIso l f π L).hom.app i)).mp
  rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc,
    projection_uniformizerInverseImageIso, Iso.inv_hom_id_app_assoc]

/-- A correspondence coefficient transition on the projected positive
uniformizer reductions. -/
def cmHarrisUniformizerCorrespondenceCoefficient (c₁ c₂ : Y ⟶ X)
    (α : L ⋙ I[c₂] ⟶ L ⋙ I[c₁]) : U[L] ⋙ J[c₂] ⟶ U[L] ⋙ J[c₁] :=
  (cmHarrisUniformizerInverseImageIso l c₂ π L).hom ≫ cmHarrisUniformizerMap l π α ≫
    (cmHarrisUniformizerInverseImageIso l c₁ π L).inv

/-- The correspondence maps on all projected stages commute with the
quotient projections to the positive uniformizer powers. -/
@[reassoc]
theorem projection_cmHarrisUniformizerCorrespondenceCoefficient (c₁ c₂ : Y ⟶ X)
    (α : L ⋙ I[c₂] ⟶ L ⋙ I[c₁]) (i : ℕᵒᵖ) :
    J[c₂].map (cmHarrisUniformizerProjection l π L i) ≫
        (cmHarrisUniformizerCorrespondenceCoefficient l π c₁ c₂ α).app i =
      (projectedCorrespondenceCoefficient factors l c₁ c₂ α).app pos[i] ≫
        J[c₁].map (cmHarrisUniformizerProjection l π L i) := by
  simp only [cmHarrisUniformizerCorrespondenceCoefficient, NatTrans.comp_app,
    projection_uniformizerInverseImageIso_assoc, projection_cmHarrisUniformizerMap_assoc,
    projection_uniformizerInverseImageIso_inv, projectedCorrespondenceCoefficient_app,
    Category.assoc]

/-- The two pairs of uniformizer comparisons for a commuting square agree
with the geometric inverse-image comparison. -/
@[reassoc]
theorem cmHarrisUniformizerInverseImageIso_square {X' Y' : Scheme.{0}}
    (f : Y ⟶ X) (i : X' ⟶ X) (j : Y' ⟶ Y) (g : Y' ⟶ X')
    (h : j ≫ f = g ≫ i) (L : ℕᵒᵖ ⥤ ModuleSheaf X Rcoeff) (n : ℕᵒᵖ) :
    J[j].map ((cmHarrisUniformizerInverseImageIso l f π L).hom.app n) ≫
        (cmHarrisUniformizerInverseImageIso l j π (L ⋙ I[f])).hom.app n ≫
        (cmHarrisUniformizerMap l π (Functor.whiskerLeft L (inverseImageSquare Rcoeff f i j g h).hom)).app n =
      (inverseImageSquare O f i j g h).hom.app (U[L].obj n) ≫
        J[g].map ((cmHarrisUniformizerInverseImageIso l i π L).hom.app n) ≫
        (cmHarrisUniformizerInverseImageIso l g π (L ⋙ I[i])).hom.app n := by
  let q := cmHarrisUniformizerProjection l π L n
  have : Epi (J[j].map (J[f].map q)) := (J[j]).map_epi _
  apply (cancel_epi (J[j].map (J[f].map q))).mp
  have hn := (inverseImageSquare O f i j g h).hom.naturality q
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, ← J[j].map_comp_assoc, projection_uniformizerInverseImageIso,
    J[j].map_comp, Category.assoc, projection_uniformizerInverseImageIso_assoc,
    projection_cmHarrisUniformizerMap, Functor.whiskerLeft_app,
    ← J[g].map_comp_assoc, projection_uniformizerInverseImageIso, J[g].map_comp,
    Category.assoc, projection_uniformizerInverseImageIso]
  exact inverseImageExtendScalarsIso_square_assoc ev f i j g h (L.obj pos[n]) _

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
