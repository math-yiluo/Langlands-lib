import Langlands.Geometry.Building.TowerGaloisTransport
import Langlands.Geometry.Building.ScalarExtensionIndependence.TowerCoherence
import Langlands.Geometry.Building.SplitTorusTranslationBaseChange
import Langlands.GroupScheme.ComponentFieldEmbeddings
import Langlands.Geometry.Building.ScalarExtensionIndependence.TransportCharts

/-! # Coherence of the identifications in a three-step field tower -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.GaloisPointComparison

private theorem baseChange_map_fst {B S : Scheme.{u}} (b : S ⟶ B) {G H : GroupScheme B}
    (f : G ⟶ H) :
    ((GroupScheme.baseChange b).map f).hom.hom.left ≫ pullback.fst H.X.hom b =
      pullback.fst G.X.hom b ≫ f.hom.hom.left := by
  change pullback.lift (pullback.fst G.X.hom b ≫ f.hom.hom.left) (pullback.snd G.X.hom b)
    (by rw [Category.assoc, Over.w, pullback.condition]) ≫ pullback.fst H.X.hom b = _
  exact pullback.lift_fst _ _ _

attribute [reassoc] baseChange_map_fst

variable (k ℓ F E : Type u) [Field k] [Field ℓ] [Field F] [Field E]
  [Algebra k ℓ] [Algebra k F] [Algebra k E] [Algebra ℓ F] [Algebra ℓ E] [Algebra F E]
  [IsScalarTower k ℓ F] [IsScalarTower k ℓ E] [IsScalarTower k F E] [IsScalarTower ℓ F E]

set_option maxHeartbeats 600000 in
/-- The two successive comparisons from the triple pullback to the direct
base change preserve the same projections. -/
theorem towerBaseChangeIso_coherence (G : GroupScheme (Spec (CommRingCat.of k))) :
    (GroupScheme.baseChange (baseMap F E)).mapIso (towerBaseChangeIso k ℓ F G) ≪≫
        towerBaseChangeIso k F E G =
      towerBaseChangeIso ℓ F E (baseChanged k ℓ G) ≪≫ towerBaseChangeIso k ℓ E G := by
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Grp.comp_hom_hom,
      Over.comp_left, Category.assoc, towerBaseChangeIso_hom_fst]
    have h := baseChange_map_fst_assoc (baseMap F E) (towerBaseChangeIso k ℓ F G).hom
      (pullback.fst G.X.hom (baseMap k F))
    refine h.trans ?_
    rw [towerBaseChangeIso_hom_fst]
    have h' := congrArg (fun q => q ≫ pullback.fst G.X.hom (baseMap k ℓ))
      (towerBaseChangeIso_hom_fst ℓ F E (baseChanged k ℓ G))
    rw [← Category.assoc, ← Category.assoc]
    exact h'.symm
  · exact (Over.w _).trans (Over.w _).symm

set_option maxHeartbeats 450000 in
/-- Successive rational section extensions in a field tower agree with direct
section extension. -/
theorem fieldEmbeddingSectionHom_comp_apply (G : GroupScheme (Spec (CommRingCat.of k)))
    (g : rationalPoints (baseChanged k ℓ G)) :
    fieldEmbeddingSectionHom k F E G (fieldEmbeddingSectionHom k ℓ F G g) =
      fieldEmbeddingSectionHom k ℓ E G g := by
  apply (baseChangeCoeffEquiv k E G).injective
  simp only [baseChangeCoeffEquiv_fieldEmbeddingSectionHom]
  exact DFunLike.congr_fun (GaloisPoint.relativeExtend_comp k ℓ F E G)
    (baseChangeCoeffEquiv k ℓ G g)

end Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

variable {k ℓ F E : Type u} [Field k] [Field ℓ] [Field F] [Field E]
  [Algebra k ℓ] [Algebra k F] [Algebra k E] [Algebra ℓ F] [Algebra ℓ E] [Algebra F E]
  [IsScalarTower k ℓ F] [IsScalarTower k ℓ E] [IsScalarTower k F E] [IsScalarTower ℓ F E]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k ℓ)) T
local notation "T_F" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k F)) T
local notation "TℓF" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap ℓ F)) Tℓ
local notation "qF" => torusTowerIso k ℓ F T
local notation "qE" => torusTowerIso k ℓ E T
local notation "t" => torusTowerIso k F E T
local notation "tℓ" => torusTowerIso ℓ F E Tℓ

set_option maxHeartbeats 450000 in
/-- The real direction for a split scalar extension is compatible with changing
the presentation of the torus to the intermediate base change. -/
theorem splitCocharacterBaseChange_tower_rebase
    (hTF : IsSplitTorus (T_F).toGrp) (hTℓF : IsSplitTorus (TℓF).toGrp)
    (z : V T_F) :
    cocharacterRealCongr qE ((cocharacterRealCongr t).symm
      (splitCocharacterBaseChange (K := E) T_F hTF z)) =
    (cocharacterRealCongr tℓ).symm
      (splitCocharacterBaseChange (K := E) TℓF hTℓF (cocharacterRealCongr qF z)) := by
  let l := (cocharacterRealCongr qE).toLinearMap.comp
    ((cocharacterRealCongr t).symm.toLinearMap.comp
      (splitCocharacterBaseChange (K := E) T_F hTF).toLinearMap)
  let r := (cocharacterRealCongr tℓ).symm.toLinearMap.comp
    ((splitCocharacterBaseChange (K := E) TℓF hTℓF).toLinearMap.comp
      (cocharacterRealCongr qF).toLinearMap)
  have hlr : l = r := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro x ν
    change cocharacterRealCongr qE ((cocharacterRealCongr t).symm
        (splitCocharacterBaseChange (K := E) T_F hTF (x ⊗ₜ[ℤ] ν))) =
      (cocharacterRealCongr tℓ).symm
        (splitCocharacterBaseChange (K := E) TℓF hTℓF (cocharacterRealCongr qF (x ⊗ₜ[ℤ] ν)))
    simp only [splitCocharacterBaseChange_tmul, cocharacterRealCongr_tmul,
      cocharacterRealCongr_symm_tmul, cocharacterLattice.baseChange_comp, Category.assoc]
    have h := congrArg (fun q => (t).inv ≫ q ≫ (tℓ).inv) (torusTowerIso_coherence k ℓ F E T)
    have hs : (t).inv ≫ (qE).hom =
        (CommGroupScheme.baseChange (algebraBaseMap F E)).map (qF).hom ≫ (tℓ).inv := by
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h
    rw [hs]
  exact DFunLike.congr_fun hlr z

end Langlands.Geometry.Building
