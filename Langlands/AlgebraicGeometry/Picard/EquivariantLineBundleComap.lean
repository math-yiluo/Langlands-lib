import Langlands.AlgebraicGeometry.Picard.EquivariantLineBundle
import Langlands.AlgebraicGeometry.Modules.PullbackTransport

/-! # Pulling back equivariant line bundles along relation-preserving chart maps -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard.EquivariantLineBundle

open Langlands.SchemeModule.RigidifiedModule

variable {E : EtaleEquivalenceRelation.{u}} (B : EquivariantLineBundle E)

/-- The transport of an equivariant line bundle on a pair obtained by precomposition, up to
equality of the precomposed points, is the module-level transport along the precomposed map. -/
theorem transport_hom_eq_transport {T W : Scheme.{u}} (k : W ⟶ T) (a b : T ⟶ E.U)
    {x y : W ⟶ E.U} (hx : k ≫ a = x) (hy : k ≫ b = y) (h : E.Related a b)
    (h' : E.Related x y) :
    (B.transport x y h').hom.hom =
      Langlands.Scheme.Modules.transport k hx hy (B.transport a b h).hom.hom := by
  subst hx hy
  rw [B.transport_precompose k a b h h']
  change (Scheme.Modules.pullbackComp k a).inv.app ((LineBundle.forget E.U).obj B.bundle) ≫
      (Scheme.Modules.pullback k).map (B.transport a b h).hom.hom ≫
        (Scheme.Modules.pullbackComp k b).hom.app ((LineBundle.forget E.U).obj B.bundle) = _
  unfold Langlands.Scheme.Modules.transport
  have e₁ : (Langlands.Scheme.Modules.compIso k a (k ≫ a) rfl ((LineBundle.forget E.U).obj B.bundle)).inv =
      (Scheme.Modules.pullbackComp k a).inv.app ((LineBundle.forget E.U).obj B.bundle) := by
    rw [← cancel_epi (Langlands.Scheme.Modules.compIso k a (k ≫ a) rfl ((LineBundle.forget E.U).obj B.bundle)).hom,
      Iso.hom_inv_id, Langlands.Scheme.Modules.compIso_hom, compHom_rfl, Iso.hom_inv_id_app]
    rfl
  rw [e₁, Langlands.Scheme.Modules.compIso_hom, compHom_rfl]

variable {E' : EtaleEquivalenceRelation.{u}} (f : E'.U ⟶ E.U)
  (hf : ∀ {T : Scheme.{u}} (a b : T ⟶ E'.U), E'.Related a b → E.Related (a ≫ f) (b ≫ f))

/-- The transport of the pulled-back bundle on a pair of points of `E'.U`: the transport of
`B` on the composite pair, conjugated by the composition isomorphisms. -/
def comapTransport {T : Scheme.{u}} (a b : T ⟶ E'.U) (h : E'.Related a b) :
    (LineBundle.pullback a).obj ((LineBundle.pullback f).obj B.bundle) ≅
      (LineBundle.pullback b).obj ((LineBundle.pullback f).obj B.bundle) :=
  (LineBundle.pullbackComp a f).app B.bundle ≪≫ B.transport (a ≫ f) (b ≫ f) (hf a b h) ≪≫
    ((LineBundle.pullbackComp b f).app B.bundle).symm

theorem comapTransport_hom {T : Scheme.{u}} (a b : T ⟶ E'.U) (h : E'.Related a b) :
    (B.comapTransport f hf a b h).hom.hom =
      (Scheme.Modules.pullbackComp a f).hom.app ((LineBundle.forget E.U).obj B.bundle) ≫
        (B.transport (a ≫ f) (b ≫ f) (hf a b h)).hom.hom ≫
          (Scheme.Modules.pullbackComp b f).inv.app ((LineBundle.forget E.U).obj B.bundle) :=
  rfl

theorem comapTransport_self {T : Scheme.{u}} (a : T ⟶ E'.U) (h : E'.Related a a) :
    B.comapTransport f hf a a h = Iso.refl _ := by
  rw [comapTransport, B.transport_self, Iso.refl_trans, Iso.self_symm_id]

theorem comapTransport_trans {T : Scheme.{u}} (a b c : T ⟶ E'.U) (hab : E'.Related a b)
    (hbc : E'.Related b c) (hac : E'.Related a c) :
    B.comapTransport f hf a b hab ≪≫ B.comapTransport f hf b c hbc =
      B.comapTransport f hf a c hac := by
  simp only [comapTransport, Iso.trans_assoc, Iso.symm_self_id_assoc]
  rw [← Iso.trans_assoc (B.transport (a ≫ f) (b ≫ f) _), B.transport_trans]

theorem comapTransport_precompose {T W : Scheme.{u}} (k : W ⟶ T) (a b : T ⟶ E'.U)
    (h : E'.Related a b) (h' : E'.Related (k ≫ a) (k ≫ b)) :
    B.comapTransport f hf (k ≫ a) (k ≫ b) h' =
      ((LineBundle.pullbackComp k a).app ((LineBundle.pullback f).obj B.bundle)).symm ≪≫
        (LineBundle.pullback k).mapIso (B.comapTransport f hf a b h) ≪≫
          (LineBundle.pullbackComp k b).app ((LineBundle.pullback f).obj B.bundle) := by
  ext1
  apply ObjectProperty.hom_ext
  change (Scheme.Modules.pullbackComp (k ≫ a) f).hom.app ((LineBundle.forget E.U).obj B.bundle) ≫
      (B.transport ((k ≫ a) ≫ f) ((k ≫ b) ≫ f) (hf _ _ h')).hom.hom ≫
        (Scheme.Modules.pullbackComp (k ≫ b) f).inv.app ((LineBundle.forget E.U).obj B.bundle) =
    (Scheme.Modules.pullbackComp k a).inv.app ((Scheme.Modules.pullback f).obj ((LineBundle.forget E.U).obj B.bundle)) ≫
      (Scheme.Modules.pullback k).map
        ((Scheme.Modules.pullbackComp a f).hom.app ((LineBundle.forget E.U).obj B.bundle) ≫
          (B.transport (a ≫ f) (b ≫ f) (hf a b h)).hom.hom ≫
            (Scheme.Modules.pullbackComp b f).inv.app ((LineBundle.forget E.U).obj B.bundle)) ≫
        (Scheme.Modules.pullbackComp k b).hom.app ((Scheme.Modules.pullback f).obj ((LineBundle.forget E.U).obj B.bundle))
  rw [B.transport_hom_eq_transport k (a ≫ f) (b ≫ f) (Category.assoc k a f).symm
    (Category.assoc k b f).symm (hf a b h)]
  unfold Langlands.Scheme.Modules.transport
  have ha := compHom_assoc k a f (k ≫ a) (a ≫ f) ((k ≫ a) ≫ f) rfl rfl rfl
    (Category.assoc k a f).symm ((LineBundle.forget E.U).obj B.bundle)
  have hb := compHom_assoc k b f (k ≫ b) (b ≫ f) ((k ≫ b) ≫ f) rfl rfl rfl
    (Category.assoc k b f).symm ((LineBundle.forget E.U).obj B.bundle)
  rw [compHom_rfl, compHom_rfl, compHom_rfl] at ha hb
  have ha' : (Scheme.Modules.pullbackComp (k ≫ a) f).hom.app ((LineBundle.forget E.U).obj B.bundle) ≫
      (Langlands.Scheme.Modules.compIso k (a ≫ f) ((k ≫ a) ≫ f) (Category.assoc k a f).symm
        ((LineBundle.forget E.U).obj B.bundle)).inv =
      (Scheme.Modules.pullbackComp k a).inv.app ((Scheme.Modules.pullback f).obj ((LineBundle.forget E.U).obj B.bundle)) ≫
        (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullbackComp a f).hom.app ((LineBundle.forget E.U).obj B.bundle)) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp k a).hom.app
        ((Scheme.Modules.pullback f).obj ((LineBundle.forget E.U).obj B.bundle))),
      ← cancel_mono (Langlands.Scheme.Modules.compIso k (a ≫ f) ((k ≫ a) ≫ f)
        (Category.assoc k a f).symm ((LineBundle.forget E.U).obj B.bundle)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_app_assoc]
    rw [Langlands.Scheme.Modules.compIso_hom]
    exact ha
  have hb' : (Langlands.Scheme.Modules.compIso k (b ≫ f) ((k ≫ b) ≫ f)
        (Category.assoc k b f).symm ((LineBundle.forget E.U).obj B.bundle)).hom ≫
      (Scheme.Modules.pullbackComp (k ≫ b) f).inv.app ((LineBundle.forget E.U).obj B.bundle) =
      (Scheme.Modules.pullback k).map
          ((Scheme.Modules.pullbackComp b f).inv.app ((LineBundle.forget E.U).obj B.bundle)) ≫
        (Scheme.Modules.pullbackComp k b).hom.app
          ((Scheme.Modules.pullback f).obj ((LineBundle.forget E.U).obj B.bundle)) := by
    rw [← cancel_epi ((Scheme.Modules.pullback k).map
        ((Scheme.Modules.pullbackComp b f).hom.app ((LineBundle.forget E.U).obj B.bundle))),
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Langlands.Scheme.Modules.compIso_hom, ← reassoc_of% hb,
      Iso.hom_inv_id_app]
    exact Category.comp_id _
  simp only [Category.assoc]
  rw [reassoc_of% ha', hb']
  simp only [Functor.map_comp, Category.assoc]

/-- The pullback of an equivariant line bundle along a map of charts that preserves
relatedness of test-scheme points. -/
def comap : EquivariantLineBundle E' where
  bundle := (LineBundle.pullback f).obj B.bundle
  transport a b h := B.comapTransport f hf a b h
  transport_self a h := B.comapTransport_self f hf a h
  transport_trans a b c hab hbc hac := B.comapTransport_trans f hf a b c hab hbc hac
  transport_precompose k a b h h' := B.comapTransport_precompose f hf k a b h h'

@[simp] theorem comap_bundle : (B.comap f hf).bundle = (LineBundle.pullback f).obj B.bundle :=
  rfl

theorem comap_transport {T : Scheme.{u}} (a b : T ⟶ E'.U) (h : E'.Related a b) :
    (B.comap f hf).transport a b h = B.comapTransport f hf a b h :=
  rfl

end Langlands.AlgebraicGeometry.Picard.EquivariantLineBundle
