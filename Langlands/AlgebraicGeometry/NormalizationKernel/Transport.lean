import Langlands.AlgebraicGeometry.NormalizationKernel.Display

/-! # Pulling back local representatives and conductor units -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AlgebraicGeometry.NormalizationKernel
open NormalizationUnits Picard Picard.CocycleGluing Scheme.Modules Langlands.SchemeModule Langlands.Scheme.Modules

variable {Y Z Y' Z' : Scheme.{u}} {ξ : Z ⟶ Y} {ξ' : Z' ⟶ Y'}
  {V U : Y.Opens} {V' U' : Y'.Opens} {L : RigidifiedLineBundle ξ}
  {a : Y' ⟶ Y} {b : Z' ⟶ Z} (h : ξ' ≫ a = b ≫ ξ)

lemma square_le (l : U' ≤ a ⁻¹ᵁ U) (h : ξ' ≫ a = b ≫ ξ) :
    ξ' ⁻¹ᵁ U' ≤ b ⁻¹ᵁ (ξ ⁻¹ᵁ U) := by
  change _ ≤ (b ≫ ξ) ⁻¹ᵁ U
  rw [← h]
  exact ξ'.preimage_mono l

lemma square_app (l : U' ≤ a ⁻¹ᵁ U) (k : ξ' ⁻¹ᵁ U' ≤ b ⁻¹ᵁ (ξ ⁻¹ᵁ U)) (c : Γ(Y,U))
    (h : ξ' ≫ a = b ≫ ξ) :
    b.appLE _ _ k (ξ.app U c) = ξ'.app U' (a.appLE _ _ l c) := by
  have e : ξ.app U ≫ b.appLE _ _ k = a.appLE _ _ l ≫ ξ'.app U' := by
    rw [← Scheme.Hom.comp_appLE, ξ'.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact h.symm
  exact ConcreteCategory.congr_hom e c

lemma pull_cut {D E : Z.Opens} {D' E' : Z'.Opens} (b : Z' ⟶ Z)
    (l : E ≤ D) (l' : E' ≤ D') (i : D' ≤ b ⁻¹ᵁ D) (j : E' ≤ b ⁻¹ᵁ E) (d : Γ(Z,D)) :
    b.appLE _ _ j (cut l d) = cut l' (b.appLE _ _ i d) := by
  change b.appLE _ _ _ (Z.presheaf.map _ d) = Z'.presheaf.map _ (b.appLE _ _ _ d)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_map]

include h

lemma pull_frame (L : RigidifiedLineBundle ξ) (k : ξ' ⁻¹ᵁ U' ≤ b ⁻¹ᵁ (ξ ⁻¹ᵁ U)) :
    frame ((RigidifiedLineBundle.pullback a b h).obj L) (ξ' ⁻¹ᵁ U') =
      ((RigidifiedModule.squarePullbackIso a b h).hom.app L.obj.carrier).app (ξ' ⁻¹ᵁ U')
        (sectionPullbackLE b ((Scheme.Modules.pullback ξ).obj L.obj.carrier) k (frame L (ξ ⁻¹ᵁ U))) := by
  let H := ((RigidifiedModule.squarePullbackIso a b h).hom.app L.obj.carrier)
  have e : frame ((RigidifiedLineBundle.pullback a b h).obj L) ⊤ = H.app ⊤
      (sectionPullbackLE b ((Scheme.Modules.pullback ξ).obj L.obj.carrier) (le_refl (b ⁻¹ᵁ ⊤))
        (frame L ⊤)) := by
    apply congrArg (H.app ⊤)
    change ((Scheme.Modules.pullback b).map L.obj.rigidification.hom).app ⊤
      ((Langlands.Scheme.Modules.pullbackUnitIso b).inv.app ⊤ (1 : Γ(Z',⊤))) = _
    rw [← sectionPullback_unit_one, ← sectionPullbackLE_self, pullback_map_app_sectionPullbackLE]
  rw [← frame_res _ (show ξ' ⁻¹ᵁ U' ≤ ⊤ from le_top), e]
  erw [← app_presheaf_map H, map_sectionPullbackLE,
    ← frame_res L (show ξ ⁻¹ᵁ U ≤ ⊤ from le_top), sectionPullbackLE_restrict]

lemma pull_rep (l : U' ≤ a ⁻¹ᵁ U) (k : ξ' ⁻¹ᵁ U' ≤ b ⁻¹ᵁ (ξ ⁻¹ᵁ U))
    {v : Γ(Z, ξ ⁻¹ᵁ U)ˣ} (hv : Represents L (U := U) v) :
    Represents ((RigidifiedLineBundle.pullback a b h).obj L) (U := U')
      (Units.map (b.appLE _ _ k).hom.toMonoidHom v) := by
  obtain ⟨e, he, ev⟩ := hv
  refine ⟨sectionPullbackLE a L.obj.carrier l e,
    ((he.pullbackLocalSection a).map (homOfLE l)).mono l, ?_⟩
  rw [pull_frame h L k, ← ev, sectionPullbackLE_smul, Scheme.Modules.Hom.app_smul]
  let M := L.obj.carrier
  have h1 : ξ' ⁻¹ᵁ U' ≤ (b ≫ ξ) ⁻¹ᵁ U := k
  have h2 : ξ' ⁻¹ᵁ U' ≤ (ξ' ≫ a) ⁻¹ᵁ U := ξ'.preimage_mono l
  have h0 : pullbackLocalSection ξ e = sectionPullbackLE ξ M (le_refl (ξ ⁻¹ᵁ U)) e :=
    (sectionPullbackLE_self ξ M U e).symm
  rw [h0]
  simp only [RigidifiedModule.squarePullbackIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [pullbackComp_hom_sectionPullbackLE b ξ M le_rfl k h1,
    pullbackCongr_hom_sectionPullbackLE h.symm M h1 h2,
    pullbackComp_inv_sectionPullbackLE ξ' a M l (le_refl (ξ' ⁻¹ᵁ U')) h2, sectionPullbackLE_self]
  rfl

lemma pull_proj (inj : ∀ W, Function.Injective (ξ.app W))
    {s : Sections ξ} {s' : Sections ξ'} (hs : Matches L s)
    (hs' : Matches ((RigidifiedLineBundle.pullback a b h).obj L) s')
    (l : U' ≤ a ⁻¹ᵁ U) (k : ξ' ⁻¹ᵁ U' ≤ b ⁻¹ᵁ (ξ ⁻¹ᵁ U))
    {v : Γ(Z, ξ ⁻¹ᵁ U)ˣ} (hv : proj ξ (U := U) v = res ξ s U) :
    proj ξ' (U := U') (Units.map (b.appLE _ _ k).hom.toMonoidHom v) = res ξ' s' U' := by
  refine TopCat.Presheaf.IsSheaf.section_ext (Q ξ').property ?_
  intro x hx
  obtain ⟨D, hy, w, hw⟩ := rep_local L (a x)
  let W := U ⊓ D
  have j : W ≤ U := inf_le_left
  have hW : Represents L (U := W) (ur (ξ.preimage_mono j) v) :=
    common_frame (hw.shrink inf_le_right)
      ((proj_shrink ξ j hv).trans (hs _ _ (hw.shrink inf_le_right)).symm) inj
  let W' := U' ⊓ a ⁻¹ᵁ W
  have j' : W' ≤ U' := inf_le_left
  have m : W' ≤ a ⁻¹ᵁ W := inf_le_right
  have n := square_le m h
  have hrep := pull_rep h m n hW
  have eq : Units.map (b.appLE _ _ n).hom.toMonoidHom (ur (ξ.preimage_mono j) v) =
      ur (ξ'.preimage_mono j') (Units.map (b.appLE _ _ k).hom.toMonoidHom v) :=
    Units.ext (pull_cut b (ξ.preimage_mono j) (ξ'.preimage_mono j') k n v.val)
  refine ⟨W', j', ⟨hx, l hx, hy⟩, ?_⟩
  rw [← proj_res ξ' j', ← eq, hs' _ _ hrep]
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma pull_displays {B B' : Type u} [CommRing B] [CommRing B']
    {β : Γ(Z, ξ ⁻¹ᵁ V) →+* B} {β' : Γ(Z', ξ' ⁻¹ᵁ V') →+* B'} (φ : B →+* B')
    (l : V' ≤ a ⁻¹ᵁ V) (k : ξ' ⁻¹ᵁ V' ≤ b ⁻¹ᵁ (ξ ⁻¹ᵁ V))
    (hb : ∀ d, β' (b.appLE _ _ k d) = φ (β d)) (inj : ∀ W, Function.Injective (ξ.app W))
    {s : Sections ξ} {s' : Sections ξ'} (hs : Matches L s)
    (hs' : Matches ((RigidifiedLineBundle.pullback a b h).obj L) s')
    {w : Bˣ} (hd : Displays ξ β s w) : Displays ξ' β' s' (Units.map φ.toMonoidHom w) := by
  obtain ⟨c, d, e, v, hd, he, hc, hv, hp⟩ := hd
  let c' := a.appLE _ _ l c
  have m : Y'.basicOpen c' ≤ a ⁻¹ᵁ Y.basicOpen c := by
    unfold c'
    rw [Scheme.basicOpen_appLE]; exact inf_le_right
  have n := square_le m h
  refine ⟨c', b.appLE _ _ k d, b.appLE _ _ k e, Units.map (b.appLE _ _ n).hom.toMonoidHom v,
    by rw [hb, hd]; rfl, by rw [hb, he, ← map_inv]; rfl, ?_, ?_, pull_proj h inj hs hs' m n hp⟩
  · rw [← map_mul, hc, square_app l k c h]
  · change b.appLE _ _ n v.val = _
    rw [hv, pull_cut b _ (ξ'.preimage_mono (Y'.basicOpen_le c')) k n]

end Langlands.AlgebraicGeometry.NormalizationKernel
