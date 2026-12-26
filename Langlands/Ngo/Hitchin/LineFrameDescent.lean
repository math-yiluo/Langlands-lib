import Langlands.Ngo.Hitchin.LineFrameOrder
import Langlands.Ngo.Hitchin.GmFrameProduct
import Langlands.Ngo.ToralTwist.MatrixDescent
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.AlgebraicGeometry.Modules.TensorSections

/-! # Descent of a homogeneous function on the frame torsor -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.SchemeModule Langlands.SchemeModule.RigidifiedModule
open Langlands.GroupScheme
open scoped AlgebraicGeometry.Scheme.Modules CategoryTheory.MonoidalCategory
namespace Langlands.Ngo.Hitchin.LineFrameSection
open GmFrame

local notation "pb" => Scheme.Modules.pullback
variable {Y : Scheme.{u}} {Z W V : Over Y} {D : LineBundle Y} {n : ℕ}

private lemma unit_app {A B : Scheme.{u}} (f : A ⟶ B) (a : Γ(B, ⊤)) :
    (pullbackUnitIso f).hom.app ⊤ (sectionPullbackLE f (structureModule B)
      (U := ⊤) (V := ⊤) le_top a) = f.appTop a := by
  rw [sectionPullbackLE_self]
  have h := congrArg (fun φ => φ.app ⊤ a) (pullbackUnitAdjunction A B f)
  rw [Adjunction.homEquiv_unit] at h
  exact h

private lemma power_map (e : LineFrame D W) (g : V ⟶ W)
    (s : PulledSection (tensorPow D.obj n) W) :
    ((e.restrict g).power n).hom.app ⊤ (PulledSection.map _ g s) =
      g.left.appTop ((e.power n).hom.app ⊤ s) := by
  let M := tensorPow D.obj n
  have he : compHom g.left W.hom V.hom g.w M ≫ ((e.restrict g).power n).hom =
      (pb g.left).map (e.power n).hom ≫ (pullbackUnitIso g.left).hom := by
    rw [LineFrame.power_restrict, evaluateFrame, Iso.trans_hom, Iso.symm_hom,
      ← compIso_hom, Iso.hom_inv_id_assoc]
    rfl
  have h := congrArg (fun k => k.app ⊤ (sectionPullbackLE g.left ((pb W.hom).obj M)
    (V := ⊤) (U := ⊤) le_top s)) he
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, pullback_map_app_sectionPullbackLE] at h
  exact h.trans (unit_app g.left _)

private lemma power_change (e e' : LineFrame D W) (s : PulledSection (tensorPow D.obj n) W) :
    (e'.power n).hom.app ⊤ s = (e.ratio e').val ^ n * (show Γ(W.left, ⊤) from (e.power n).hom.app ⊤ s) := by
  let θ := (e.power n).symm ≪≫ e'.power n
  have hθ : (e'.power n).hom = (e.power n).hom ≫ θ.hom := by simp [θ]
  have hc : unitEndCoefficient θ.hom ⊤ = (e.ratio e').val ^ n :=
    congrArg Units.val (LineFrame.power_ratio e e' n)
  rw [hθ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact (unitEndCoefficient_app θ.hom ⊤ _).trans (by rw [hc, mul_comm])

variable (F : LineFrameSection D Z n)

private def expanded (f : W ⟶ Z) (e : LineFrame D W) : PulledSection (tensorPow D.obj n) W :=
  (e.power n).inv.app ⊤ (F.value f e)

private lemma expanded_spec (f : W ⟶ Z) (e : LineFrame D W) :
    (e.power n).hom.app ⊤ (F.expanded f e) = F.value f e := by
  rw [expanded, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.inv_hom_id]
  rfl

private lemma expanded_natural (f : W ⟶ Z) (g : V ⟶ W) (e : LineFrame D W) (e' : LineFrame D V) :
    PulledSection.map _ g (F.expanded f e) = F.expanded (g ≫ f) e' := by
  apply (ConcreteCategory.bijective_of_isIso ((e'.power n).hom.app ⊤)).injective
  rw [expanded_spec, power_change (e.restrict g) e', power_map, expanded_spec,
    F.natural, F.change (g ≫ f) (e.restrict g) e']

/-- Descent along the frame torsor. Every frame recovers the prescribed coefficient. -/
lemma exists_section [(tensorPow D.obj n).IsQuasicoherent] :
    ∃ s : PulledSection (tensorPow D.obj n) Z, ∀ {W : Over Y} (f : W ⟶ Z) (e : LineFrame D W),
      (e.power n).hom.app ⊤ (PulledSection.map _ f s) = F.value f e := by
  let L : PicardGroupoid Y := Core.mk D
  let P := frameTorsor L
  have : IsAffineHom (Gm Y).toGrp.X.hom := isAffineHom_gm Y
  have : IsAffineHom P.X.hom := P.affine
  let e {W : Over Y} (a : W ⟶ Over.mk P.X.hom) : LineFrame D W :=
    toTriv W.hom (frameEquiv L W a)
  obtain ⟨s, hs⟩ := GradeDescent.Cocycle.glue_sections (M := tensorPow D.obj n) (T := Z)
    P.X.hom (fun f a => F.expanded f (e a)) (fun f a g b => F.expanded_natural f g _ _)
  refine ⟨s, ?_⟩
  intro W f t
  let a : W ⟶ Over.mk P.X.hom := (frameEquiv L W).symm (ofTriv W.hom (L := L) t)
  have ha : e a = t := by unfold e a; rw [Equiv.apply_symm_apply, toTriv_ofTriv]
  rw [hs f a, ha, expanded_spec]

private lemma zero_ideal {A B : Scheme.{u}} (g : A ⟶ B) (M : B.Modules)
    [SheafOfModules.IsInvertible M] (s : GlobalSections M)
    (t : (pb g).obj M ≅ structureModule A) (hA : IsAffineOpen (⊤ : A.Opens)) :
    (((sectionHom M s).zeroLocus.comap g).ideal ⟨⊤, hA⟩) =
      Ideal.span {(show Γ(A, ⊤) from t.hom.app ⊤
        (sectionPullbackLE g M (U := ⊤) (V := ⊤) le_top s))} := by
  have : SheafOfModules.IsInvertible.{u,u,u} (structureModule B) :=
    Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ B.Modules)
  have : SheafOfModules.IsInvertible.{u,u,u} ((pb g).obj (structureModule B)) := .pullback inferInstance
  have : SheafOfModules.IsInvertible.{u,u,u} ((pb g).obj M) := .pullback inferInstance
  let a := sectionPullbackLE g (structureModule B) (U := ⊤) (V := ⊤) le_top (1 : Γ(B, ⊤))
  have ha : Scheme.Modules.IsFreeGenerator (M := (pb g).obj (structureModule B)) (U := ⊤) a := by
    unfold a
    rw [sectionPullbackLE_self]
    exact Scheme.Modules.IsFreeGenerator.pullback_unit_app_top g
      (Scheme.Modules.isFreeGenerator_one ⊤)
  have hb := Scheme.Modules.IsFreeGenerator.app_hom t.symm (Scheme.Modules.isFreeGenerator_one ⊤)
  rw [Scheme.Modules.Hom.comap_zeroLocus]
  apply Scheme.Modules.Hom.ideal_zeroLocus _ _ ha hb
  apply (ConcreteCategory.bijective_of_isIso (t.hom.app ⊤)).injective
  have hs : (sectionHom M s).app ⊤ (1 : Γ(B, ⊤)) = s := by
    rw [sectionHom_app_one]
    exact Scheme.Modules.presheaf_map_id_apply _ _
  unfold a
  rw [pullback_map_app_sectionPullbackLE, hs, Scheme.Modules.Hom.app_smul,
    Iso.symm_hom, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]
  exact (mul_one (show Γ(A, ⊤) from t.hom.app ⊤
    (sectionPullbackLE g M (U := ⊤) (V := ⊤) le_top s))).symm

variable {k K : Type u} [Field k] [Field K] {X : Over (Spec (.of k))}
  {v : Spec (.of K) ⟶ Spec (.of k)} {L : LineBundle X.left}

/-- The pulled-back section cuts out the series ideal in every disc frame. -/
lemma exists_zero_ideal (G : LineFrameSection L (family X (Over.mk v)) n)
    [SheafOfModules.IsInvertible (tensorPow L.obj n)] :
    ∃ ψ : structureModule (family X (Over.mk v)).left ⟶
      (pb (family X (Over.mk v)).hom).obj (tensorPow L.obj n),
      ∀ (d : FormalDisc X v) (e : LineFrame L (Over.mk d.toCurve)),
        discIdeal d.map ψ.zeroLocus = Ideal.span {G.series d e} := by
  obtain ⟨s, hs⟩ := G.exists_section
  let Z := family X (Over.mk v)
  let M := tensorPow L.obj n
  have : SheafOfModules.IsInvertible.{u,u,u} ((pb Z.hom).obj M) := .pullback inferInstance
  refine ⟨sectionHom ((pb Z.hom).obj M) s, ?_⟩
  intro d e
  let f : Over.mk d.toCurve ⟶ Z := Over.homMk d.map rfl
  let t := compIso d.map Z.hom d.toCurve rfl M ≪≫ e.power n
  have h : t.hom.app ⊤ (sectionPullbackLE d.map ((pb Z.hom).obj M) (U := ⊤) (V := ⊤)
      le_top s) = G.value f e := by
    rw [show t.hom = _ by exact Iso.trans_hom _ _, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply]
    exact hs f e
  unfold discIdeal
  rw [zero_ideal d.map _ s t (isAffineOpen_top _), Ideal.map_span, Set.image_singleton]
  exact congrArg (fun b : Γ(Spec (.of (PowerSeries K)), ⊤) =>
    Ideal.span {((Scheme.ΓSpecIso (.of (PowerSeries K))).hom b : PowerSeries K)}) h

end Langlands.Ngo.Hitchin.LineFrameSection
