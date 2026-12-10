import Langlands.Geometry.EtaleProductRingProjection
import Langlands.Cohomology.DivisibleSystem.PowerReductionMaps
import Langlands.Cohomology.DivisibleSystem.PowerReductionTransport

/-! # Limits of projected power reductions of coefficients -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleProductRingProjection

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor
open _root_.CategoryTheory.Limits Opposite
open EtaleCohomologyAction EtaleDerivedSections
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.LinearAlgebra.ModuleProductRingProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {ι : Type u} [DecidableEq ι] (A : ι → Type u) [∀ i, CommRing (A i)] (l : ι)
variable {X : Scheme.{u}}

set_option hygiene false in
local notation "R" => (∀ i, A i)
set_option hygiene false in
local notation "O" => A l
set_option hygiene false in
local notation "ev" => Pi.evalRingHom A l
set_option hygiene false in
local notation "E" => sheafExtendScalars ev X
set_option hygiene false in
local notation "Ext" => ModuleCat.extendScalars ev

private theorem monotoneSucc : Monotone Nat.succ := fun _ _ h => Nat.succ_le_succ h

set_option hygiene false in
local notation "shift" => monotoneSucc.functor.op

/-- Projection to a coefficient factor commutes with the inverse limit of
positive power reductions, and the comparison intertwines compatible
endomorphisms of the functors evaluating the coefficients. -/
theorem factorPowerReductionLimit_intertwines
    (L : ℕᵒᵖ ⥤ ModuleSheaf X R) (π : O)
    {m e : ℕ} (he : 0 < e) (hπ : Associated (m : O) (π ^ e))
    (hL : IsPowerCokernelSystem (m : R) L id)
    (H : ModuleSheaf X R ⥤ ModuleCat.{u} R) (H' : ModuleSheaf X O ⥤ ModuleCat.{u} O)
    (ξ : E ⋙ H' ≅ H ⋙ Ext) (T : H ⟶ H) (T' : H' ⟶ H')
    (h : ∀ G, T'.app ((E).obj G) ≫ ξ.hom.app G = ξ.hom.app G ≫ (Ext).map (T.app G)) :
    let Lπ := shift ⋙ refinedPowerSystem π (L ⋙ E)
    ∃ eH : (Ext).obj (limit (L ⋙ H)) ≅ limit (Lπ ⋙ H'),
      (Ext).map (limMap (whiskerLeft L T)) ≫ eH.hom =
        eH.hom ≫ limMap (whiskerLeft Lπ T') := by
  have : (Ext).IsRightAdjoint := (restrictScalarsAdjExtendScalars A l).isRightAdjoint
  have : (sheafRestrictScalars ev X).Additive := ⟨by
    intros
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    rfl⟩
  have : (E).Additive := (sheafExtendRestrictScalarsAdj ev X).left_adjoint_additive
  have hP : IsPowerCokernelSystem (m : O) (L ⋙ E) id :=
    IsPowerCokernelSystem.map E (by
      intro n G
      simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Functor.map_nsmul, (E).map_id]) hL
  have hr (n : ℕ) : n ≤ e * n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ e from he)
  let Q := refinedPowerSystem π (L ⋙ E)
  let Lπ := shift ⋙ Q
  let proj := refinedPowerProjection π (L ⋙ E)
  let eA := preservesLimitIso Ext (L ⋙ H) ≪≫ HasLimit.isoOfNatIso
    (associator L H Ext ≪≫ isoWhiskerLeft L ξ.symm ≪≫ (associator L E H').symm)
  let eB := refinedPowerLimitIso π (L ⋙ E)
    (show Monotone (e * ·) from fun _ _ hmn => Nat.mul_le_mul_left e hmn) hr
    (IsPowerCokernelSystem.of_associated_pow hπ hP) H'
  have : (shift).Initial := initial_of_le_reindex monotoneSucc Nat.le_succ
  let eC : limit (Q ⋙ H') ≅ limit (Lπ ⋙ H') :=
    (Functor.Initial.limitIso shift (Q ⋙ H')).symm ≪≫ HasLimit.isoOfNatIso (associator shift Q H').symm
  let eH := eA ≪≫ eB ≪≫ eC
  have hA (s : ℕᵒᵖ) : eA.hom ≫ limit.π ((L ⋙ E) ⋙ H') s =
      (Ext).map (limit.π (L ⋙ H) s) ≫ ξ.inv.app (L.obj s) := by
    simp only [eA, Iso.trans_hom, Category.assoc, HasLimit.isoOfNatIso_hom_π,
      NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app, associator_hom_app,
      Iso.symm_hom, associator_inv_app, Category.id_comp, Category.comp_id,
      preservesLimitIso_hom_π_assoc]
  have hproj (r : ℕᵒᵖ) :
      eH.hom ≫ limit.π (Lπ ⋙ H') r = (Ext).map (limit.π (L ⋙ H) ((shift).obj r)) ≫
        ξ.inv.app (L.obj ((shift).obj r)) ≫ H'.map (proj.app ((shift).obj r)) := by
    simp only [eH, eB, eC, Iso.trans_hom, Category.assoc, HasLimit.isoOfNatIso_hom_π,
      Iso.symm_hom, associator_inv_app, Functor.Initial.limitIso_inv, Category.comp_id,
      limit.pre_π, refinedPowerLimitIso_hom_eq_limMap]
    rw [limMap_π, reassoc_of% (hA ((shift).obj r))]
    rfl
  have hξ (G : ModuleSheaf X R) : (Ext).map (T.app G) ≫ ξ.inv.app G =
      ξ.inv.app G ≫ T'.app ((E).obj G) := by
    let c := ξ.app G
    change (Ext).map (T.app G) ≫ c.inv = c.inv ≫ T'.app ((E).obj G)
    apply (cancel_mono c.hom).mp
    have hc : T'.app ((E).obj G) ≫ c.hom = c.hom ≫ (Ext).map (T.app G) := h G
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hc, Iso.inv_hom_id_assoc]
  refine ⟨eH, ?_⟩
  change (Ext).map (limMap (whiskerLeft L T)) ≫ eH.hom =
    eH.hom ≫ limMap (whiskerLeft Lπ T')
  apply limit.hom_ext
  intro r
  rw [Category.assoc, hproj, ← (Ext).map_comp_assoc, limMap_π, (Ext).map_comp,
      Category.assoc, whiskerLeft_app, reassoc_of% (hξ (L.obj ((shift).obj r)))]
  rw [Category.assoc, limMap_π, reassoc_of% (hproj r)]
  exact congrArg (fun t => (Ext).map (limit.π (L ⋙ H) ((shift).obj r)) ≫
    ξ.inv.app (L.obj ((shift).obj r)) ≫ t) ((T').naturality (proj.app ((shift).obj r))).symm

end Langlands.Geometry.EtaleProductRingProjection
