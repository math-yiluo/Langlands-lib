import Langlands.GroupScheme.TorsorSheafModel
import Langlands.GroupScheme.TorsorClassifyingStack.Models

/-! # Scheme models for fppf sheaf torsors under affine groups -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.PresheafTorsor.Fppf

variable {S U : Scheme.{u}} {G : GroupScheme S} (P : Fppf G)

private def orbitEquiv {T : Over S} (x : P.F.obj (op T)) : (T ⟶ G.X) ≃ P.F.obj (op T) where
  toFun g := P.action.act g x
  invFun y := P.action.diff x y
  left_inv g := (P.action.eq_diff (g := g) (x := x) rfl).symm
  right_inv y := P.action.diff_act x y

private def projection (q : U ⟶ S) (T : Over U) : (Over.map q).obj T ⟶ Over.mk q :=
  Over.homMk T.hom rfl

/-- A section over `U` identifies the restriction of the torsor with the
functor of points of the base change of the group to `U`. -/
def representationOfSection (q : U ⟶ S) (x : P.F.obj (op (Over.mk q))) :
    ((Over.map q).op ⋙ P.F).RepresentableBy ((Over.pullback q).obj G.X) where
  homEquiv {T} := ((Over.mapPullbackAdj q).homEquiv T G.X).symm.trans
    (P.orbitEquiv (P.F.map (projection q T).op x))
  homEquiv_comp := by
    intro T T' f g
    have e : projection q T = (Over.map q).map f ≫ projection q T' :=
      Over.OverMorphism.ext (Over.w f).symm
    change P.action.act (((Over.mapPullbackAdj q).homEquiv T G.X).symm (f ≫ g))
      (P.F.map (projection q T).op x) = P.F.map ((Over.map q).map f).op
        (P.action.act (((Over.mapPullbackAdj q).homEquiv T' G.X).symm g)
          (P.F.map (projection q T').op x))
    rw [P.action.naturality, Adjunction.homEquiv_naturality_left_symm, e,
      op_comp, P.F.map_comp, ConcreteCategory.comp_apply]

private lemma hasSection (q : U ⟶ S)
    (hq : Sieve.overEquiv (Over.mk (𝟙 S)) (sectionSieve P.F _) q) :
    Nonempty (P.F.obj (op (Over.mk q))) := by
  have h : Nonempty (P.F.obj (op (Over.mk (q ≫ 𝟙 S)))) :=
    (Sieve.overEquiv_iff (sectionSieve P.F (Over.mk (𝟙 S))) q).mp hq
  rwa [Category.comp_id] at h

/-- Every fppf sheaf torsor for an affine flat group locally of finite
presentation is represented by an affine fppf scheme over the base. -/
theorem representabilityStatement : RepresentabilityStatement.{u} := by
  intro S G hAff hFlat hLfp P
  let R : Sieve S := Sieve.overEquiv (Over.mk (𝟙 S)) (sectionSieve P.F _)
  have hR : R ∈ Scheme.fppfTopology S := P.locallyNonempty (Over.mk (𝟙 S))
  have : Surjective G.X.hom := CocycleTorsor.surjective_groupScheme_hom G
  let N : ∀ {U : Scheme.{u}} (q : U ⟶ S), R q →
      FppfTorsor.DescentModel.Model ((Over.map q).op ⋙ P.F) := fun {_} q hq =>
    { X := (Over.pullback q).obj G.X
      iso := Functor.RepresentableBy.equivUliftYonedaIso.{u+1} _ _
        (P.representationOfSection q (P.hasSection q hq).some)
      affine := by
        set_option backward.isDefEq.respectTransparency false in
          exact MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q hAff
      flat := inferInstanceAs (Flat (pullback.snd G.X.hom q))
      lfp := inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom q))
      surj := inferInstanceAs (Surjective (pullback.snd G.X.hom q)) }
  obtain ⟨X, ⟨e⟩, hflat, hlfp, hsurj⟩ :=
    FppfTorsor.DescentModel.exists_representation P.isSheaf hR N
  exact ⟨X, (P.action.realize e).affine, hflat, hlfp, hsurj, ⟨e⟩⟩

end Langlands.GroupScheme.PresheafTorsor.Fppf
