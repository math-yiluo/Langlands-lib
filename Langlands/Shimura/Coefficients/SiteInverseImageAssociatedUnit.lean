import Langlands.Shimura.Coefficients.SiteInverseImageAssociated

/-! # The unit on constant associated sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients.SiteInverseImage

variable {C D : Type*} [Category* C] [Category* D] [HasBinaryProducts C] [HasBinaryProducts D]
  {J : GrothendieckTopology C} {S : GrothendieckTopology D}
  (F : C ⥤ D) [F.IsContinuous J S] [PreservesLimitsOfShape (Discrete WalkingPair) F]
  (R : Type u) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{u} R
set_option hygiene false in
local notation "push" => F.sheafPushforwardContinuous Mod J S
set_option hygiene false in
local notation "CJ" => constantSheaf J Mod
set_option hygiene false in
local notation "CS" => constantSheaf S Mod

variable {L : Sheaf J Mod ⥤ Sheaf S Mod} (adj : L ⊣ push)
  [HasSheafify J Mod] [HasSheafify S Mod] {t : C}
  (ht : IsTerminal t) (hFt : IsTerminal (F.obj t))

/-- The unit into the direct image of the corresponding constant sheaf. -/
def inverseImageConstantUnit (M : Mod) : (CJ).obj M ⟶ (push).obj ((CS).obj M) :=
  (adj.homEquiv _ _) ((inverseImageConstantIso F R adj ht hFt).hom.app M)

omit [HasBinaryProducts C] [HasBinaryProducts D] [PreservesLimitsOfShape (Discrete WalkingPair) F] in
/-- On terminal sections the unit into the direct image of a constant sheaf
corresponds to its constant section map. -/
theorem inverseImageConstantUnit_homEquiv (M : Mod) :
    ((constantSheafAdj J Mod ht).homEquiv _ _) (inverseImageConstantUnit F R adj ht hFt M) =
      ((constantSheafAdj S Mod hFt).homEquiv _ _) (𝟙 ((CS).obj M)) := by
  change (((constantSheafAdj J Mod ht).comp adj).homEquiv _ _)
      ((inverseImageConstantIso F R adj ht hFt).hom.app M) = _
  exact Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _

omit [HasBinaryProducts C] [HasBinaryProducts D] [PreservesLimitsOfShape (Discrete WalkingPair) F] in
/-- The unit on constants extends the constant-presheaf unit on every chart. -/
@[reassoc]
theorem inverseImageConstantUnit_toSheafify (M : Mod) :
    toSheafify J ((Functor.const Cᵒᵖ).obj M) ≫ (inverseImageConstantUnit F R adj ht hFt M).hom =
      Functor.whiskerLeft F.op (toSheafify S ((Functor.const Dᵒᵖ).obj M)) := by
  let α := toSheafify J ((Functor.const Cᵒᵖ).obj M) ≫
    (inverseImageConstantUnit F R adj ht hFt M).hom
  let β := Functor.whiskerLeft F.op (toSheafify S ((Functor.const Dᵒᵖ).obj M))
  have h := inverseImageConstantUnit_homEquiv F R adj ht hFt M
  have ht' : α.app (op t) = β.app (op t) := by
    change α.app (op t) = (toSheafify S ((Functor.const Dᵒᵖ).obj M)).app (op (F.obj t)) ≫ 𝟙 _ at h
    rw [Category.comp_id] at h
    exact h
  apply NatTrans.ext
  funext U
  let b := (ht.from U.unop).op
  have hα := α.naturality b
  have hβ := β.naturality b
  change 𝟙 M ≫ α.app U = α.app (op t) ≫ _ at hα
  change 𝟙 M ≫ β.app U = β.app (op t) ≫ _ at hβ
  rw [Category.id_comp, ht'] at hα
  rw [Category.id_comp] at hβ
  exact hα.trans hβ.symm

variable {G : Type u} [Group G] (Y : Action C G)

set_option hygiene false in
local notation "Y'" => (F.mapAction G).obj Y

/-- After transposing to the direct image, the comparison of associated sheaves
acts on the cover sections by the unit for constant sheaves and the comparison
of the product objects. -/
@[reassoc]
theorem inverseImageConstantAssociatedMap_unit_inclusion (M : Action Mod G) :
    (adj.homEquiv _ _) ((inverseImageConstantAssociatedMap F R adj Y ht hFt).app M) ≫
        (push).map (inclusion S Y' (((CS).mapAction G).obj M)) =
      inclusion J Y (((CJ).mapAction G).obj M) ≫
        (productSheaf J Y.V).map (inverseImageConstantUnit F R adj ht hFt M.V) ≫
          (directImageProductIso F R Y.V).hom.app ((CS).obj M.V) := by
  let e := (inverseImageConstantIso F R adj ht hFt).hom.app M.V
  rw [← Adjunction.homEquiv_naturality_right, inverseImageConstantAssociatedMap_inclusion,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  erw [homEquiv_inverseImageProductMap F R adj Y.V ((CJ).obj M.V)]
  have he := (directImageProductIso (J := J) F R Y.V).hom.naturality e
  simp only [Functor.comp_map] at he
  simp only [Category.assoc]
  erw [← he, ← Functor.map_comp_assoc]

/-- On every object with a lift to the cover, evaluation of the analytified
section is the constant-sheaf unit applied to the original evaluation. -/
theorem inverseImageConstantAssociatedMap_unit_evaluation (M : Action Mod G)
    {V : C} (a : V ⟶ Y.V) :
    ((adj.homEquiv _ _) ((inverseImageConstantAssociatedMap F R adj Y ht hFt).app M)).hom.app
        (op V) ≫
      (inclusion S Y' (((CS).mapAction G).obj M)).hom.app (op (F.obj V)) ≫
        ((CS).obj M.V).obj.map (prod.lift (F.map a) (𝟙 (F.obj V))).op =
    (inclusion J Y (((CJ).mapAction G).obj M)).hom.app (op V) ≫
      ((CJ).obj M.V).obj.map (prod.lift a (𝟙 V)).op ≫
        (inverseImageConstantUnit F R adj ht hFt M.V).hom.app (op V) := by
  let g := prod.lift a (𝟙 V)
  let g' := prod.lift (F.map a) (𝟙 (F.obj V))
  let T := (CJ).obj M.V
  let T' := (CS).obj M.V
  let η := inverseImageConstantUnit F R adj ht hFt M.V
  have hg : F.map g ≫ prodComparison F Y.V V = g' := by
    apply prod.hom_ext <;> simp [g, g', ← Functor.map_comp]
  have hg' : g' ≫ inv (prodComparison F Y.V V) = F.map g := by
    rw [← hg, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have he := congrArg (fun r => r.hom.app (op V))
    (inverseImageConstantAssociatedMap_unit_inclusion F R adj ht hFt Y M)
  change _ ≫ (inclusion S Y' (((CS).mapAction G).obj M)).hom.app (op (F.obj V)) =
    (inclusion J Y (((CJ).mapAction G).obj M)).hom.app (op V) ≫
      η.hom.app (op (Y.V ⨯ V)) ≫ T'.obj.map (inv (prodComparison F Y.V V)).op at he
  rw [← Category.assoc, he, Category.assoc, Category.assoc, ← T'.obj.map_comp, ← op_comp, hg']
  exact congrArg ((inclusion J Y (((CJ).mapAction G).obj M)).hom.app (op V) ≫ ·)
    (η.hom.naturality g.op).symm

end Langlands.Shimura.Coefficients.SiteInverseImage
