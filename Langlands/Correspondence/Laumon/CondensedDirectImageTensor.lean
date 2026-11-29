import Langlands.MathlibBase
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.CondensedModulePushforwardMonoidal
import WeilConjectures.WeilSheaf.CondensedModelBaseChangeCoherence

/-! # Tensorators for direct image of condensed modules -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Obj

@[instance_reducible]
private def rightAdjointMonoidalOfEquivalence {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} {G : D ⥤ C}
    [F.Monoidal] [G.IsEquivalence] (a : F ⊣ G) : G.Monoidal := by
  letI := a.rightAdjointLaxMonoidal
  haveI : IsIso (ε G) := by
    rw [Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]
    infer_instance
  haveI : ∀ M N, IsIso (μ G M N) := fun M N ↦ by
    rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]
    infer_instance
  exact Functor.Monoidal.ofLaxMonoidal G

private theorem isMonoidal_leftAdjointUniq_of_units {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    {F F' : C ⥤ D} {G : D ⥤ C}
    [F.LaxMonoidal] [F'.LaxMonoidal] [G.Monoidal] [G.Faithful]
    (a : F ⊣ G) (b : F' ⊣ G) [IsIso a.unit]
    [a.unit.IsMonoidal] [b.unit.IsMonoidal] :
    NatTrans.IsMonoidal (a.leftAdjointUniq b).hom := by
  let u := asIso a.unit
  have : NatTrans.IsMonoidal u.hom := inferInstanceAs (NatTrans.IsMonoidal a.unit)
  have h : Functor.whiskerRight (a.leftAdjointUniq b).hom G = u.inv ≫ b.unit := by
    apply (cancel_epi u.hom).mp
    rw [← Category.assoc, u.hom_inv_id, Category.id_comp]
    exact Adjunction.unit_leftAdjointUniq_hom a b
  have : NatTrans.IsMonoidal (Functor.whiskerRight (a.leftAdjointUniq b).hom G) := by
    rw [h]
    infer_instance
  exact NatTrans.IsMonoidal.of_whiskerRight _ G

namespace AlgebraicGeometry.ProEtale.CondensedRing

-- Use the sheaf structures of the condensed module inverse- and direct-image adjunction.
attribute [local instance 4000] GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
attribute [local instance 5000] ProEtale.sheafMonoidalCategory ProEtale.sheafBraidedCategory

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

attribute [local instance 5000] monoidal_upperStar moduleLowerStarMonoidal

private theorem lowerStarIdIsMonoidal (X : Scheme.{u}) :
    NatTrans.IsMonoidal (lowerStarId Λ X).hom := by
  have : NatTrans.IsMonoidal (upperStarId Λ X).hom :=
    .of_isIso_of_δ _ (fun M N ↦ (upperStarId_hom_app_tensor_δ Λ X M N).symm)
  have h := isMonoidal_rightConjugate (Adjunction.id)
    (upperStarLowerStarAdjunction Λ (𝟙 X)) (upperStarId Λ X).hom
  rw [← conjugateIsoEquiv_apply_hom, conjugateIsoEquiv_upperStarId] at h
  let e := (lowerStarId Λ X).symm
  have : NatTrans.IsMonoidal e.hom := h
  exact inferInstanceAs (NatTrans.IsMonoidal e.inv)

variable {X Y : Scheme.{u}}

/-- Direct image along a scheme isomorphism is strong monoidal for the lax monoidal
structure induced by the inverse-image adjunction. -/
@[instance_reducible]
def moduleLowerStarStrongMonoidalOfIso (e : X ≅ Y) :
    (lowerStar Λ e.hom).Monoidal := by
  haveI : (lowerStar Λ e.hom).IsEquivalence :=
    inferInstanceAs (lowerStarEquivalenceOfIso Λ e).functor.IsEquivalence
  let m := rightAdjointMonoidalOfEquivalence (upperStarLowerStarAdjunction Λ e.hom)
  exact { toLaxMonoidal := moduleLowerStarMonoidal Λ e.hom, __ := m }

omit [IsCommMonObj Λ] in
private theorem lowerStarInvAdjunction_unit_eq (e : X ≅ Y) :
    (lowerStarInvAdjunction Λ e).unit =
      (lowerStarComp Λ e.inv e.hom ≪≫ lowerStarCongr Λ e.inv_hom_id ≪≫
        lowerStarId Λ Y).inv :=
  NatTrans.ext (funext fun M ↦
    (lowerStarEquivalenceOfIso_symm_unit_app_eq Λ e M).trans
      (lowerStarEquivalenceOfIso_counitIso_inv_app Λ e M))

private theorem lowerStarEquivCounitIsMonoidal (e : X ≅ Y) :
    NatTrans.IsMonoidal
      (lowerStarComp Λ e.inv e.hom ≪≫ lowerStarCongr Λ e.inv_hom_id ≪≫
        lowerStarId Λ Y).hom := by
  have := moduleLowerStarCompIsMonoidal Λ e.inv e.hom
  have := moduleLowerStarCongrIsMonoidal Λ e.inv_hom_id
  have := lowerStarIdIsMonoidal Λ Y
  simp only [Iso.trans_hom]
  infer_instance

private theorem lowerStarInvAdjunction_unitIsMonoidal (e : X ≅ Y) :
    NatTrans.IsMonoidal (lowerStarInvAdjunction Λ e).unit := by
  have := lowerStarEquivCounitIsMonoidal Λ e
  rw [lowerStarInvAdjunction_unit_eq]
  infer_instance

/-- Pullback along an isomorphism agrees monoidally with direct image along its
inverse, where the latter has the monoidal structure from its inverse-image adjunction. -/
theorem upperStarIsoLowerStarInv_isMonoidal (e : X ≅ Y) :
    letI : (lowerStar Λ e.inv).Monoidal := moduleLowerStarStrongMonoidalOfIso Λ e.symm
    NatTrans.IsMonoidal (upperStarIsoLowerStarInv Λ e).hom := by
  let : (lowerStar Λ e.inv).Monoidal := moduleLowerStarStrongMonoidalOfIso Λ e.symm
  let : (lowerStar Λ e.hom).Monoidal := moduleLowerStarStrongMonoidalOfIso Λ e
  have : (lowerStar Λ e.hom).IsEquivalence :=
    inferInstanceAs (lowerStarEquivalenceOfIso Λ e).functor.IsEquivalence
  have : NatTrans.IsMonoidal (lowerStarInvAdjunction Λ e).unit :=
    lowerStarInvAdjunction_unitIsMonoidal Λ e
  rw [upperStarIsoLowerStarInv_eq_leftAdjointUniq]
  exact isMonoidal_leftAdjointUniq_of_units (upperStarLowerStarAdjunction Λ e.hom)
    (lowerStarInvAdjunction Λ e)

private theorem monoidalTransport_eq {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [hG : G.Monoidal]
    (c : F ≅ G) [NatTrans.IsMonoidal c.hom] :
    Functor.Monoidal.transport c = hG := by
  apply Functor.Monoidal.toLaxMonoidal_injective
  apply Functor.LaxMonoidal.ext
  · exact (NatTrans.IsMonoidal.unit (τ := c.hom))
  · funext M N
    change (c.inv.app M ⊗ₘ c.inv.app N) ≫ μ F M N ≫ c.hom.app (M ⊗ N) = μ G M N
    rw [NatTrans.IsMonoidal.tensor (τ := c.hom), tensorHom_comp_tensorHom_assoc,
      c.inv_hom_id_app, c.inv_hom_id_app, tensorHom_id, id_whiskerRight, Category.id_comp]

/-- Transport from pullback gives the adjunction-induced strong monoidal structure
on direct image along the inverse isomorphism. -/
theorem upperStarIsoLowerStarInv_transport_eq (e : X ≅ Y) :
    Functor.Monoidal.transport (upperStarIsoLowerStarInv Λ e) =
      moduleLowerStarStrongMonoidalOfIso Λ e.symm := by
  let : (lowerStar Λ e.inv).Monoidal := moduleLowerStarStrongMonoidalOfIso Λ e.symm
  have : NatTrans.IsMonoidal (upperStarIsoLowerStarInv Λ e).hom :=
    upperStarIsoLowerStarInv_isMonoidal Λ e
  exact monoidalTransport_eq (upperStarIsoLowerStarInv Λ e)

private theorem upperStarUnitHom_counit_hom (f : X ⟶ Y)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    upperStarUnitHom Λ f ((lowerStar Λ f).obj M) ≫
        ((upperStarLowerStarAdjunction Λ f).counit.app M).hom =
      (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} f).counit.app M.X := by
  let a := upperStarLowerStarAdjunction Λ f
  let s := ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} f
  have ha : a.homEquiv ((lowerStar Λ f).obj M) M (a.counit.app M) = 𝟙 _ := by
    rw [← a.homEquiv_symm_id M, Equiv.apply_symm_apply]
  have hs : s.homEquiv ((ProEtale.lowerStar Ab.{u + 1} f).obj M.X) M.X (s.counit.app M.X) =
      𝟙 ((ProEtale.lowerStar Ab.{u + 1} f).obj M.X) := by
    rw [← s.homEquiv_symm_id M.X, Equiv.apply_symm_apply]
  have h := congrArg Mod.Hom.hom ha
  change ((upperStarLowerStarAdjunction Λ f).homEquiv ((lowerStar Λ f).obj M) M
      (a.counit.app M)).hom = _ at h
  rw [upperStarLowerStarAdjunction_homEquiv_hom, Mod.id_hom'] at h
  exact (s.homEquiv ((ProEtale.lowerStar Ab.{u + 1} f).obj M.X) M.X).injective
    (h.trans hs.symm)

set_option maxHeartbeats 500000 in
/-- On the projections to relative tensor products, the tensorator of module direct image
is the tensorator of direct image on the underlying sheaves. -/
theorem tensorObjπ_moduleLowerStar_μ_hom (f : X ⟶ Y)
    (M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    Mod.tensorObjπ ((lowerStar Λ f).obj M) ((lowerStar Λ f).obj N) ≫
        (μ (lowerStar Λ f) M N).hom =
      μ (ProEtale.lowerStar Ab.{u + 1} f) M.X N.X ≫
        (ProEtale.lowerStar Ab.{u + 1} f).map (Mod.tensorObjπ M N) := by
  let : (upperStar Λ f).OplaxMonoidal := (monoidal_upperStar Λ f).toOplaxMonoidal
  let a := upperStarLowerStarAdjunction Λ f
  let s := ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} f
  let F := ProEtale.upperStar Ab.{u + 1} f
  let G := ProEtale.lowerStar Ab.{u + 1} f
  let A := (lowerStar Λ f).obj M
  let B := (lowerStar Λ f).obj N
  let t := upperStarUnitHom Λ f (A ⊗ B) ≫
    (δ (upperStar Λ f) A B).hom ≫ (a.counit.app M ⊗ₘ a.counit.app N).hom
  have hm : (μ (lowerStar Λ f) M N).hom = s.homEquiv (A ⊗ B).X (M ⊗ N).X t := by
    rw [Adjunction.rightAdjointLaxMonoidal_μ, upperStarLowerStarAdjunction_homEquiv_hom,
      Mod.comp_hom', s.homEquiv_unit]
    rfl
  have hs : μ G M.X N.X = s.homEquiv (G.obj M.X ⊗ G.obj N.X) (M.X ⊗ N.X)
      (δ F (G.obj M.X) (G.obj N.X) ≫ (s.counit.app M.X ⊗ₘ s.counit.app N.X)) :=
    Adjunction.IsMonoidal.leftAdjoint_μ (adj := s) M.X N.X
  rw [hm, hs]
  apply s.homEquiv_naturality_left_square
  change F.map (Mod.tensorObjπ A B) ≫ upperStarUnitHom Λ f (A ⊗ B) ≫
      (δ (upperStar Λ f) A B).hom ≫ (a.counit.app M ⊗ₘ a.counit.app N).hom =
    (δ F A.X B.X ≫ (s.counit.app M.X ⊗ₘ s.counit.app N.X)) ≫ Mod.tensorObjπ M N
  calc
    _ = δ F A.X B.X ≫ (upperStarUnitHom Λ f A ⊗ₘ upperStarUnitHom Λ f B) ≫
        Mod.tensorObjπ ((upperStar Λ f).obj A) ((upperStar Λ f).obj B) ≫
          (a.counit.app M ⊗ₘ a.counit.app N).hom :=
      map_tensorObjπ_upperStarUnitHom_δ_hom_assoc Λ f A B _
    _ = _ := by
      erw [Mod.tensorObjπ_tensorHom_hom (a.counit.app M) (a.counit.app N)]
      simp only [Category.assoc]
      erw [tensorHom_comp_tensorHom_assoc,
        upperStarUnitHom_counit_hom Λ f M, upperStarUnitHom_counit_hom Λ f N]
      rfl

end AlgebraicGeometry.ProEtale.CondensedRing
