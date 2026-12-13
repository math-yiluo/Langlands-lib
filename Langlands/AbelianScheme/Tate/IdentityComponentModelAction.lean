import Langlands.AbelianScheme.Tate.SemiabelianFiniteFieldModels
import Langlands.GroupScheme.SmoothFieldComponent

/-! # Model actions on geometric identity components -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj Padic

namespace Langlands.GroupScheme.Tate.PrimeAdic

section

variable {S T D U : Scheme.{u}} (a : T ⟶ S) (b : D ⟶ T) (c : D ⟶ U) (d : U ⟶ S)
  (G : Grp (Over S))

/-- Compare two iterated pullbacks through a commutative square. -/
def modelSquareIso (h : b ≫ a = c ≫ d) :
    (Over.pullback c).mapGrp.obj ((Over.pullback d).mapGrp.obj G) ≅
      (Over.pullback b).mapGrp.obj ((Over.pullback a).mapGrp.obj G) :=
  extendModelIso (baseChangeCompIso d c G).symm a b h

theorem modelProjection_square (h : b ≫ a = c ≫ d) :
    modelProjection (modelSquareIso a b c d G h) ≫ pullback.fst G.X.hom a =
      pullback.fst (pullback.snd G.X.hom d) c ≫ pullback.fst G.X.hom d := by
  rw [modelSquareIso, modelProjection_extendModelIso]
  exact baseChangeCompIso_inv_fst d c G

end

section

variable {S D : Scheme.{u}} {F : Type u} [Field F] {G : Grp (Over (Spec (.of F)))}
  {X J : Grp (Over D)} {b : D ⟶ Spec (.of F)}

/-- A representative of the geometric identity component has a smooth quasi-compact
separated model whose inclusion is compatible with the specified ambient projection. -/
def HasIdentityComponentModel (e : X ≅ (Over.pullback b).mapGrp.obj G) (i : J ⟶ X) : Prop :=
  ∃ (H : Grp (Over (Spec (.of F)))) (m : H ⟶ G) (j : J ≅ (Over.pullback b).mapGrp.obj H),
    IsRelativeIdentityComponent G m ∧ Smooth H.X.hom ∧ QuasiCompact H.X.hom ∧ IsSeparated H.X.hom ∧
    modelProjection j ≫ m.hom.hom.left = i.hom.hom.left ≫ modelProjection e

theorem hasIdentityComponentModel [Smooth G.X.hom] [IsSeparated G.X.hom]
    (e : X ≅ (Over.pullback b).mapGrp.obj G) (i : J ⟶ X) (hi : IsRelativeIdentityComponent X i) :
    HasIdentityComponentModel e i := by
  obtain ⟨H, m, hm, hs, hc⟩ := RelativeIdentityComponent.smoothExistence _ G inferInstance
  have : ConnectedSpace H.X.left := GeometricallyConnected.connectedSpace_of_subsingleton (f := H.X.hom)
  have : IsOpenImmersion m.hom.hom.left := hm.isOpenImmersion
  have hsep : IsSeparated H.X.hom := by
    rw [← Over.w m.hom.hom]
    infer_instance
  let j := (hi.comp_iso e).iso (hm.baseChange b)
  refine ⟨H, m, j, hm, hs, quasiCompact_of_smooth_connected H, hsep, ?_⟩
  have hj : j.hom.hom.hom.left ≫ ((Over.pullback b).map m.hom.hom).left =
      i.hom.hom.left ≫ e.hom.hom.hom.left :=
    congrArg (fun f => f.hom.hom.left) ((hi.comp_iso e).iso_hom_comp (hm.baseChange b))
  have hw := (RelativeIdentityComponent.overPullback_isPullback b m.hom.hom).w
  unfold modelProjection
  erw [Category.assoc, ← hw, ← Category.assoc, hj, Category.assoc]

end

section

variable {S D E T : Scheme.{u}} {a : E ⟶ S} {b : D ⟶ T} {H : Grp (Over T)}
  {G : Grp (Over S)} {J : Grp (Over D)} (j : J ≅ (Over.pullback b).mapGrp.obj H)
  (v : (Over.mk (𝟙 D) ⟶ J.X) →* (Over.mk a ⟶ G.X))
  (θ : E ⟶ D) (p : H.X.left ⟶ G.X.left)

/-- A map of sections which factors through the model projection intertwines the
Tate actions of test morphisms compatible via `θ`. -/
theorem modelTateAction_compare [IsCommMonObj J.X] [IsCommMonObj G.X]
    (hv : ∀ x, (v x).left = θ ≫ x.left ≫ modelProjection j ≫ p)
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : Over.mk a ⟶ Over.mk a) (τ : Over.mk b ⟶ Over.mk b)
    (ht : σ.left ≫ θ = θ ≫ τ.left) :
    (rationalPointMap ℓ v).comp (modelTateAction j ℓ τ) =
      (rationalPointMap ℓ (precompPoints σ G)).comp (rationalPointMap ℓ v) := by
  rw [modelTateAction, ← rationalPointMap_comp, ← rationalPointMap_comp]
  congr 1
  ext x : 1
  apply Over.OverMorphism.ext
  have hx : (modelPointAction j τ x).left ≫ modelProjection j = τ.left ≫ x.left ≫ modelProjection j := by
    rw [← modelPointsEquiv_left, ← modelPointsEquiv_left, modelPointAction_apply]
    rfl
  simp only [MonoidHom.comp_apply, precompPoints_apply, Over.comp_left, hv]
  erw [← Category.assoc (modelPointAction j τ x).left, hx, ← Category.assoc σ.left, ht]
  simp only [Category.assoc]

end

end Langlands.GroupScheme.Tate.PrimeAdic
