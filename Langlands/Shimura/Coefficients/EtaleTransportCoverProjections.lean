import Langlands.Shimura.Coefficients.EtaleTransportCoverIso
import Langlands.Shimura.Coefficients.EtaleTransportCommonProduct

/-! # Projections of the common cover in a base-changed transport -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

variable {X Z X' Z' : Scheme.{u}} {p : X' ⟶ X} {q : Z' ⟶ Z} {f : Z ⟶ X} {g : Z' ⟶ X'}
  {G H : Type u} [Group G] [Group H]
  {Y : Action X.Etale G} {Y' : Action Z.Etale H}

private theorem coverEquality_hom_fst {U : Scheme.{u}} {a a' : U ⟶ X} (s : a = a') :
    ((eqToIso (congrArg (fun k => (etaleTorsorPullbackFunctor k G).obj Y) s)).hom).hom.left ≫
        pullback.fst Y.V.hom a' = pullback.fst Y.V.hom a := by
  subst a'
  simp
  exact Category.id_comp _

/-- The pullback comparison across a square respects the projection back to
its original cover. -/
@[reassoc]
theorem etaleTorsorPullbackSquareIso_hom_fst_fst (s : q ≫ f = g ≫ p) :
    ((etaleTorsorPullbackSquareIso s Y).hom).hom.left ≫
      pullback.fst (pullback.snd Y.V.hom p) g ≫ pullback.fst Y.V.hom p =
    pullback.fst (pullback.snd Y.V.hom f) q ≫ pullback.fst Y.V.hom f := by
  let e := (etaleTorsorPullbackComp f G q).app Y
  let e' := (etaleTorsorPullbackComp p G g).app Y
  let e₀ := eqToIso (congrArg (fun k => (etaleTorsorPullbackFunctor k G).obj Y) s)
  change ((e.inv.hom.left ≫ e₀.hom.hom.left) ≫ e'.hom.hom.left) ≫
      pullback.fst (pullback.snd Y.V.hom p) g ≫ pullback.fst Y.V.hom p = _
  have he : e'.hom.hom.left ≫ pullback.fst (pullback.snd Y.V.hom p) g ≫ pullback.fst Y.V.hom p =
      pullback.fst Y.V.hom (g ≫ p) := etaleObjectPullbackComp_hom_fst_fst p g Y.V
  have he' : e.hom.hom.left ≫ pullback.fst (pullback.snd Y.V.hom f) q ≫ pullback.fst Y.V.hom f =
      pullback.fst Y.V.hom (q ≫ f) := etaleObjectPullbackComp_hom_fst_fst f q Y.V
  have hi : e.inv.hom.left ≫ e.hom.hom.left = 𝟙 _ :=
    congrArg (fun r => r.hom.left) e.inv_hom_id
  simp only [Category.assoc]
  rw [he, coverEquality_hom_fst s, ← he', ← Category.assoc e.inv.hom.left, hi, Category.id_comp]

namespace EtaleTransportDatum

variable {R : Type u} [CommRing R]
  {M : Action (ModuleCat.{u} R) G} {M' : Action (ModuleCat.{u} R) H}
  (s : q ≫ f = g ≫ p) (t : EtaleTransportDatum (R := R) f Y Y' M M')

/-- The target projection of the base-changed common cover lies over the
original target projection. -/
@[reassoc]
theorem baseChange_toTarget_fst :
    (t.baseChange s).toTarget.left ≫ pullback.fst Y'.V.hom q =
      pullback.fst t.cover.V.hom q ≫ t.toTarget.left :=
  etaleObjectPullback_map_fst q t.toTarget

variable [Etale f] [Etale g]

/-- The base-changed map to the source cover lies over the original
postcomposed source map. -/
@[reassoc]
theorem baseChange_toSourcePost_fst :
    (t.baseChange s).toSourcePost.left ≫ pullback.fst Y.V.hom p =
      pullback.fst t.cover.V.hom q ≫ t.toSourcePost.left := by
  change (((etaleObjectPullback q).map t.toSource).left ≫
    (etaleTorsorPullbackSquareIso s Y).hom.hom.left ≫ pullback.fst (pullback.snd Y.V.hom p) g) ≫
      pullback.fst Y.V.hom p = pullback.fst t.cover.V.hom q ≫
        t.toSource.left ≫ pullback.fst Y.V.hom f
  simp only [Category.assoc]
  rw [etaleTorsorPullbackSquareIso_hom_fst_fst]
  erw [etaleObjectPullback_map_fst_assoc q t.toSource]

variable {U : Action X.Etale G} {U' : Action Z.Etale H} (e : U ≅ Y) (e' : U' ≅ Y')

/-- Under an endpoint identification, the postcomposed map into the source
cover recovers the original postcomposed map. -/
@[reassoc]
theorem changeEndpointCovers_toSourcePost (t : EtaleTransportDatum (R := R) f Y Y' M M') :
    (t.changeEndpointCovers e e').toSourcePost.left ≫ e.hom.hom.left = t.toSourcePost.left := by
  change (t.toSource.left ≫ ((etaleObjectPullback f).map e.inv.hom).left ≫
    pullback.fst U.V.hom f) ≫ e.hom.hom.left = t.toSource.left ≫ pullback.fst Y.V.hom f
  have he : e.inv.hom.left ≫ e.hom.hom.left = 𝟙 _ :=
    congrArg (fun r => r.hom.left) e.inv_hom_id
  simp only [Category.assoc]
  rw [etaleObjectPullback_map_fst_assoc, he, Category.comp_id]

end EtaleTransportDatum

end Langlands.Shimura.Coefficients
