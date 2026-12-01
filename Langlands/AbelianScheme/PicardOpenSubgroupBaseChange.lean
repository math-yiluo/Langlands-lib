import Langlands.GroupScheme.RelativeIdentityComponent.GeometricallyConnected
import Langlands.AbelianScheme.PicardOpenSubgroup
import Langlands.GroupScheme.Lie.SmoothOpenSubgroup
import Langlands.GroupScheme.RelativeIdentityComponent.OpenSubgroup
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceBaseChange
import Langlands.AbelianScheme.GroupSchemeSubalgebraDescentProof

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
open CategoryTheory.MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Open subgroups of the Picard functor: representation and base change

For a morphism `p : Y ⟶ S` whose Picard functor `Pic_{Y/S}` is represented by `Q`, an open
subgroup `G` of `Pic_{Y/S}` (`IsPicardOpenSubgroup`) gives a homomorphism of group schemes
`G ⟶ Q` which is an open immersion (`picardOpenSubgroupHom`). Open subgroups of the Picard
functor are stable under base change (`IsPicardOpenSubgroup.baseChange`). Over a field, an
open subgroup inclusion of a smooth, geometrically connected group scheme into a group scheme
locally of finite type is its relative identity component
(`isRelativeIdentityComponent_of_isOpenImmersion`).
-/

namespace Langlands.AbelianScheme

section IdentityComponent

/-- Over a field, an open subgroup inclusion of a smooth geometrically connected group scheme
into a group scheme locally of finite type is its relative identity component. -/
theorem isRelativeIdentityComponent_of_isOpenImmersion {k : Type u} [Field k]
    {P G : GroupScheme (Spec (.of k))} [LocallyOfFiniteType G.X.hom] [Smooth P.X.hom]
    [GeometricallyConnected P.X.hom] (j : P ⟶ G) [IsOpenImmersion j.hom.hom.left] :
    Langlands.GroupScheme.IsRelativeIdentityComponent G j := by
  have : Smooth G.X.hom := Langlands.GroupScheme.smooth_of_smooth_open_subgroup G P j
  simpa using Langlands.GroupScheme.RelativeIdentityComponent.comp_open j (𝟙 P)
    (Langlands.GroupScheme.isRelativeIdentityComponent_id_of_geometricallyConnected P)

end IdentityComponent

section PicardGroupScheme

variable {S Y : Scheme.{u}} (p : Y ⟶ S) {Q : Over S}
  (e : (picardFunctor p).obj.RepresentableBy Q)

/-- The commutative group scheme structure on a scheme `Q` representing the relative Picard
functor `Pic_{Y/S}`, whose group law is the tensor product of invertible modules. -/
def picardCommGroupScheme : CommGroupScheme S :=
  letI := GrpObj.ofRepresentableBySheafify (Scheme.fppfTopology.over S) (picardPresheafGrp p) Q e
  { X := Q
    comm := isCommMonObj_ofRepresentableBySheafify (Scheme.fppfTopology.over S)
      (picardPresheafGrp p) (fun Y (x y : (pullback p Y.unop.hom).Pic) => mul_comm x y) e }

/-- The representation of `Pic_{Y/S}` by `picardCommGroupScheme p e` on `T`-points, as an
isomorphism of groups. -/
def picardHomMulEquiv (T : Over S) :
    (T ⟶ (picardCommGroupScheme p e).X) ≃* (picardFunctorGrp p).obj (op T) where
  toEquiv := e.homEquiv
  map_mul' a b :=
    homEquiv_mul_ofRepresentableBySheafify (Scheme.fppfTopology.over S) (picardPresheafGrp p) e
      a b

@[simp] theorem picardHomMulEquiv_apply (T : Over S) (a : T ⟶ (picardCommGroupScheme p e).X) :
    picardHomMulEquiv p e T a = e.homEquiv a := rfl

/-- The representation `e` turns the tensor product of invertible modules into the group law of
`picardCommGroupScheme p e`. -/
theorem isPicardMul_picardCommGroupScheme :
    IsPicardMul p (A := (picardCommGroupScheme p e).X) e :=
  fun {_} L M =>
    homEquiv_symm_toSheafify_mul (Scheme.fppfTopology.over S) (picardPresheafGrp p) e L M

variable {G : GroupScheme S}
  (φ : (Langlands.AlgebraicGeometry.AlgebraicSpace.schemeYoneda S).obj G.X ⟶
    (picardFunctor p).obj)

/-- The morphism `G ⟶ Q` classifying a morphism `φ` from the functor of points of `G` to the
Picard functor. -/
def picardOpenSubgroupMap : G.X ⟶ (picardCommGroupScheme p e).X :=
  e.homEquiv.symm (φ.app (op G.X) (ULift.up (𝟙 G.X)))

/-- The classifying morphism `picardOpenSubgroupMap p e φ` corresponds to `φ` on `T`-points. -/
theorem homEquiv_comp_picardOpenSubgroupMap {T : Over S} (a : T ⟶ G.X) :
    e.homEquiv (a ≫ picardOpenSubgroupMap p e φ) = φ.app (op T) (ULift.up a) := by
  rw [e.homEquiv_comp, picardOpenSubgroupMap, Equiv.apply_symm_apply]
  rw [← NatTrans.naturality_apply]
  simp

variable {p e φ}

/-- The classifying morphism of an open subgroup of `Pic_{Y/S}` is multiplicative on
`T`-points. -/
theorem picardOpenSubgroupMap_mul (hφ : IsPicardOpenSubgroup p G φ) {T : Over S}
    (a b : T ⟶ G.X) :
    (a * b) ≫ picardOpenSubgroupMap p e φ =
      (a ≫ picardOpenSubgroupMap p e φ) * (b ≫ picardOpenSubgroupMap p e φ) := by
  apply (picardHomMulEquiv p e T).injective
  rw [map_mul]
  simp only [picardHomMulEquiv_apply]
  obtain ⟨h, hh⟩ := hφ.2 T
  rw [homEquiv_comp_picardOpenSubgroupMap, homEquiv_comp_picardOpenSubgroupMap,
    homEquiv_comp_picardOpenSubgroupMap, ← hh, ← hh, ← hh, map_mul]

/-- The classifying morphism of an open subgroup of `Pic_{Y/S}` preserves the unit on
`T`-points. -/
theorem picardOpenSubgroupMap_one (hφ : IsPicardOpenSubgroup p G φ) (T : Over S) :
    (1 : T ⟶ G.X) ≫ picardOpenSubgroupMap p e φ = 1 := by
  apply (picardHomMulEquiv p e T).injective
  rw [map_one, picardHomMulEquiv_apply, homEquiv_comp_picardOpenSubgroupMap]
  obtain ⟨h, hh⟩ := hφ.2 T
  rw [← hh, map_one]

/-- The classifying morphism of an open subgroup of `Pic_{Y/S}` is a homomorphism of group
objects. -/
theorem isMonHom_picardOpenSubgroupMap (hφ : IsPicardOpenSubgroup p G φ) :
    IsMonHom (picardOpenSubgroupMap p e φ) where
  one_hom := by
    have h := picardOpenSubgroupMap_one (e := e) hφ (𝟙_ (Over S))
    rw [Hom.one_def, Hom.one_def, CartesianMonoidalCategory.toUnit_unit, Category.id_comp,
      Category.id_comp] at h
    exact h
  mul_hom := by
    have h2 := picardOpenSubgroupMap_mul (e := e) hφ
      (CartesianMonoidalCategory.fst G.X G.X) (CartesianMonoidalCategory.snd G.X G.X)
    rw [Hom.mul_def, Hom.mul_def, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
      at h2
    rw [h2]
    congr 1

/-- The classifying morphism of an open subgroup of `Pic_{Y/S}` is an open immersion. -/
theorem isOpenImmersion_picardOpenSubgroupMap (hφ : IsPicardOpenSubgroup p G φ) :
    IsOpenImmersion (picardOpenSubgroupMap p e φ).left := by
  refine Langlands.AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion.projection hφ.1
    ((Functor.RepresentableBy.equivUliftYonedaIso _ _ e).hom) (𝟙 _)
    (picardOpenSubgroupMap p e φ) (IsPullback.of_horiz_isIso ⟨?_⟩)
  ext T ⟨b⟩
  exact (homEquiv_comp_picardOpenSubgroupMap p e φ (T := T.unop) b).symm

/-- The homomorphism of group schemes `G ⟶ Q` classifying an open subgroup `G` of `Pic_{Y/S}`,
for a scheme `Q` representing `Pic_{Y/S}`. -/
def picardOpenSubgroupHom (hφ : IsPicardOpenSubgroup p G φ) :
    G ⟶ (picardCommGroupScheme p e).toGrp :=
  letI := isMonHom_picardOpenSubgroupMap (e := e) hφ
  Grp.homMk (picardOpenSubgroupMap p e φ)

end PicardGroupScheme

section BaseChange

open Langlands.AlgebraicGeometry.AlgebraicSpace (schemeYoneda restrictPresheaf
  schemeYonedaBaseChangeIso relative_restrictPresheaf_map)

variable {S S' X Y : Scheme.{u}} {x : X ⟶ S} {t : S' ⟶ S} {y : Y ⟶ S'} {j : Y ⟶ X}

/-- The adjunction bijection of `Over.map t ⊣ Over.pullback t` as an isomorphism of groups,
for a group object `G` over `S` and its base change along `t`. -/
def mapPullbackAdjMulEquiv (t : S' ⟶ S) (G : GroupScheme S) (U : Over S') :
    ((Over.map t).obj U ⟶ G.X) ≃* (U ⟶ ((GroupScheme.baseChange t).obj G).X) :=
  { (Over.mapPullbackAdj t).homEquiv U G.X with
    map_mul' := Langlands.GroupScheme.mapPullbackAdj_homEquiv_mul t }

/-- Naturality of the base change isomorphism `AlgebraicGeometry.picardFunctorIsoOfIsPullback`
on sections. -/
theorem picardFunctorIsoOfIsPullback_hom_naturality (h : IsPullback j y x t) {Z T : Over S'}
    (g : Z ⟶ T) (v : ((Over.map t).op ⋙ (picardFunctor x).obj).obj (op T)) :
    (picardFunctorIsoOfIsPullback h).hom.app (op Z)
      (((Over.map t).op ⋙ (picardFunctor x).obj).map g.op v) =
    (picardFunctor y).obj.map g.op ((picardFunctorIsoOfIsPullback h).hom.app (op T) v) :=
  NatTrans.naturality_apply _ _ _

/-- Let `g : Z ⟶ T` be a morphism of `S'`-schemes and `v ∈ Pic_{X/S}(T)`. If the class of an
invertible module `a` on `Y ×_{S'} Z` is the pullback along `g` of the base change of `v` to
`Pic_{Y/S'}(T)`, then the class of the corresponding invertible module on `X ×_S Z` is the
pullback of `v` along `g`. -/
theorem toPicardFunctor_pic_map_inv_eq (h : IsPullback j y x t) {Z T : Over S'} (g : Z ⟶ T)
    (a : (pullback y Z.hom).Pic) (v : ((Over.map t).op ⋙ (picardFunctor x).obj).obj (op T))
    (ha : (toPicardFunctor y).app (op Z) a =
      (picardFunctor y).obj.map g.op ((picardFunctorIsoOfIsPullback h).hom.app (op T) v)) :
    (toPicardFunctor x).app ((Over.map t).op.obj (op Z))
        (Scheme.Pic.map (pullbackIsoOfIsPullback h Z).inv a) =
      ((Over.map t).op ⋙ (picardFunctor x).obj).map g.op v := by
  apply (mono_iff_injective ((picardFunctorIsoOfIsPullback h).hom.app (op Z))).1 inferInstance
  refine (picardFunctorIsoOfIsPullback_hom_app_toPicardFunctor h (op Z) _).trans ?_
  refine Eq.trans ?_ (picardFunctorIsoOfIsPullback_hom_naturality h g v).symm
  refine Eq.trans ?_ ha
  refine congrArg ((toPicardFunctor y).app (op Z)) ?_
  exact (Scheme.Pic.map_comp _ _ a).symm.trans
    ((congrArg (fun m => Scheme.Pic.map m a) (Iso.hom_inv_id _)).trans (Scheme.Pic.map_id a))

/-- The base change isomorphism `Pic_{X/S}(T) ≅ Pic_{Y/S'}(T)` of
`AlgebraicGeometry.picardFunctorIsoOfIsPullback`, for a scheme `T` over `S'`, as a homomorphism
of groups. -/
def picardFunctorBaseChangeHom (h : IsPullback j y x t) (T : Over S') :
    (picardFunctorGrp x).obj (op ((Over.map t).obj T)) →* (picardFunctorGrp y).obj (op T) :=
  MonoidHom.mk' (fun s => (picardFunctorIsoOfIsPullback h).hom.app (op T) s) fun s s' => by
    refine SheafifyGrp.ext_of_imageSieve (J := Scheme.fppfTopology.over S')
      (P := picardPresheafGrp y ⋙ forget GrpCat)
      ((picardFunctorIsoOfIsPullback h).hom.app (op T) s)
      ((picardFunctorIsoOfIsPullback h).hom.app (op T) s')
      ((picardFunctorIsoOfIsPullback h).hom.app (op T) s') fun Z g a b _ ha hb _ => ?_
    refine Eq.trans ?_ (map_sheafify_mul (Scheme.fppfTopology.over S') (picardPresheafGrp y)
      _ _ g a b ha hb).symm
    refine (picardFunctorIsoOfIsPullback_hom_naturality h g (s * s')).symm.trans ?_
    have ka := toPicardFunctor_pic_map_inv_eq h g a s ha
    have kb := toPicardFunctor_pic_map_inv_eq h g b s' hb
    refine (congrArg ((picardFunctorIsoOfIsPullback h).hom.app (op Z))
      (map_sheafify_mul (Scheme.fppfTopology.over S) (picardPresheafGrp x) s s'
        ((Over.map t).map g) _ _ ka kb)).trans ?_
    refine (picardFunctorIsoOfIsPullback_hom_app_toPicardFunctor h (op Z) _).trans ?_
    refine congrArg ((toPicardFunctor y).app (op Z)) ?_
    refine (Scheme.Pic.map_mul _ _ _).trans ?_
    rw [← Scheme.Pic.map_comp, ← Scheme.Pic.map_comp, Iso.hom_inv_id, Scheme.Pic.map_id,
      Scheme.Pic.map_id]

/-- The base change to `S'` of a morphism `φ` from the functor of points of a group scheme `G`
over `S` to `Pic_{X/S}`: a morphism from the functor of points of the base change of `G` to
`Pic_{Y/S'}`, for a cartesian square exhibiting `y : Y ⟶ S'` as the base change of `x`. -/
def picardBaseChangeMap (h : IsPullback j y x t) (G : GroupScheme S)
    (φ : (schemeYoneda S).obj G.X ⟶ (picardFunctor x).obj) :
    (schemeYoneda S').obj ((GroupScheme.baseChange t).obj G).X ⟶ (picardFunctor y).obj :=
  (schemeYonedaBaseChangeIso t G.X).hom ≫ (restrictPresheaf t).map φ ≫
    (picardFunctorIsoOfIsPullback h).hom

/-- Open subgroups of the Picard functor are stable under base change. -/
theorem IsPicardOpenSubgroup.baseChange (h : IsPullback j y x t) {G : GroupScheme S}
    {φ : (schemeYoneda S).obj G.X ⟶ (picardFunctor x).obj} (hφ : IsPicardOpenSubgroup x G φ) :
    IsPicardOpenSubgroup y ((GroupScheme.baseChange t).obj G) (picardBaseChangeMap h G φ) := by
  refine ⟨?_, fun T => ?_⟩
  · unfold picardBaseChangeMap Langlands.AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion
    exact MorphismProperty.RespectsIso.precomp _ (schemeYonedaBaseChangeIso t G.X).hom _
      (MorphismProperty.RespectsIso.postcomp _ (picardFunctorIsoOfIsPullback h).hom _
        (relative_restrictPresheaf_map _ hφ.1))
  · obtain ⟨hT, hhT⟩ := hφ.2 ((Over.map t).obj T)
    refine ⟨(picardFunctorBaseChangeHom h T).comp
      (hT.comp (mapPullbackAdjMulEquiv t G T).symm.toMonoidHom), fun a => ?_⟩
    change (picardFunctorIsoOfIsPullback h).hom.app (op T)
      (hT (((Over.mapPullbackAdj t).homEquiv T G.X).symm a)) = _
    rw [hhT]
    rfl

end BaseChange

end Langlands.AbelianScheme
