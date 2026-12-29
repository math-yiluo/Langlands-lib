import Langlands.Endoscopy.Cover.PreimageLattice
import Langlands.GroupScheme.SimplyConnected.CommutatorCoverImage
import Langlands.GroupScheme.Torus.PointedMorphismDescent
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport

/-! # The two projections agree modulo coroots -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open scoped _root_.CategoryTheory.MonObj
open GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

namespace PreimageLattice

section Lift

variable {k : Type u} [Field k] {G C D : GroupScheme (Spec (CommRingCat.of k))}
  {R T U : CommGroupScheme (Spec (CommRingCat.of k))}

/-- A lift as a morphism of schemes to a torus can be normalized to a
homomorphic lift without changing its projection. -/
theorem normalize (hR : IsTorus R.toGrp) (hU : IsTorus U.toGrp) (d : U ⟶ T) (m : R ⟶ T)
    (v : R.X ⟶ U.X) (hv : v ≫ (CommGroupScheme.groupHom d).hom.hom =
      (CommGroupScheme.groupHom m).hom.hom) : ∃ u : R ⟶ U, u ≫ d = m := by
  let w := ((1 : R.X ⟶ R.X) ≫ v)⁻¹ * v
  have h₁ : η[R.X] ≫ w = η[U.X] := by
    rw [MonObj.one_eq_one,MonObj.one_eq_one]
    dsimp only [w]
    rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,MonObj.comp_one,inv_mul_cancel]
  refine ⟨Additive.ofMul (hR.homOfPointedMorphism hU w h₁),?_⟩
  apply Additive.toMul.injective
  apply Grp.hom_ext
  change w ≫ (CommGroupScheme.groupHom d).hom.hom = (CommGroupScheme.groupHom m).hom.hom
  dsimp only [w]
  rw [MonObj.mul_comp,GrpObj.inv_comp,Category.assoc,hv,MonObj.one_comp,inv_one,one_mul]

/-- Conjugating the second projection changes the discrepancy by a
commutator, which lifts through the simply connected derived cover. -/
theorem difference (hR : IsTorus R.toGrp) (hU : IsTorus U.toGrp)
    {l : D ⟶ G} {π : C ⟶ D} (h : IsSimplyConnectedDerivedCover l π)
    (j : T.toGrp ⟶ G) (i : U.toGrp ⟶ C) (d : U ⟶ T)
    (P : IsPullback i.hom.hom (CommGroupScheme.groupHom d).hom.hom (π ≫ l).hom.hom j.hom.hom)
    (y : R.X ⟶ C.X) (s : R.toGrp ⟶ G) (t m : R ⟶ T)
    (hy : (y ≫ (π ≫ l).hom.hom) * ((CommGroupScheme.groupHom t).hom.hom ≫ j.hom.hom) = s.hom.hom)
    (g : rationalPoints G) (hg : s ≫ (G.innerIso g).hom = CommGroupScheme.groupHom m ≫ j) :
    ∃ u : R ⟶ U, u ≫ d = m - t := by
  obtain ⟨c,hc⟩ := h.exists_comp_eq_commutator (G.constantPoint g R.X) s.hom.hom
  have he : (c * y) ≫ (π ≫ l).hom.hom =
      (CommGroupScheme.groupHom (m - t)).hom.hom ≫ j.hom.hom := by
    have h₁ := congrArg (fun f => f.hom.hom) hg
    rw [Grp.comp_hom_hom,Grp.comp_hom_hom,comp_innerIso_hom] at h₁
    have h₂ : (CommGroupScheme.groupHom (m - t)).hom.hom =
        (CommGroupScheme.groupHom m).hom.hom * (CommGroupScheme.groupHom t).hom.hom⁻¹ := by
      have hw : 𝟙 R.X ≫ (CommGroupScheme.groupHom (m - t)).hom.hom =
          (𝟙 R.X ≫ (CommGroupScheme.groupHom m).hom.hom) *
            (𝟙 R.X ≫ (CommGroupScheme.groupHom t).hom.hom)⁻¹ :=
        (congrArg Additive.toMul ((evalPoint (G := R) (𝟙 R.X)).map_sub m t)).trans (div_eq_mul_inv _ _)
      simpa only [Category.id_comp] using hw
    rw [h₂,MonObj.mul_comp,MonObj.mul_comp,GrpObj.inv_comp,hc,← h₁,← hy]
    group
  exact normalize hR hU d _ (P.lift _ _ he) (P.lift_snd _ _ he)

end Lift

section Comparison

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} {a b : Choice k G}
  {A : AutomorphicAction a.torus.toGrp a.cover} {R : CommGroupScheme (Spec (CommRingCat.of k))}
  (D : GeometricPreimage a A b R)

/-- The pullback equation after extending the field. -/
theorem equation (E : Type u) [Field E] [Algebra k E] :
    let B := GroupScheme.baseChange (algebraBaseMap k E)
    let F := CommGroupScheme.baseChange (algebraBaseMap k E)
    ∃ y : (F.obj R).X ⟶ (B.obj a.cover).X, (y ≫
      (B.map (a.covering ≫ a.derivedInclusion)).hom.hom) *
      ((CommGroupScheme.groupHom (F.map D.t)).hom.hom ≫ (B.map a.inclusion).hom.hom) =
        (CommGroupScheme.groupHom (F.map D.r) ≫ B.map b.inclusion).hom.hom := by
  have he := D.pb.w
  rw [subgroupProductMap,MonObj.comp_mul,← Category.assoc,← Category.assoc,lift_fst,lift_snd] at he
  have he' := congrArg (_root_.CategoryTheory.Over.pullback (algebraBaseMap k E)).map he
  rw [Functor.map_mul,Functor.map_comp,Functor.map_comp,Functor.map_comp] at he'
  exact ⟨(_root_.CategoryTheory.Over.pullback (algebraBaseMap k E)).map D.y,he'⟩

/-- The difference after comparison factors through the preimage torus. -/
theorem factors (hR : IsTorus R.toGrp)
    {g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)}
    {e : (CommGroupScheme.baseChange (algebraBaseMap k K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap k K)).obj a.torus}
    (he : b.IsConjugationComparison K a g e) :
    let F := CommGroupScheme.baseChange (algebraBaseMap k K)
    ∃ u : F.obj R ⟶ F.obj a.scTorus,
      u ≫ F.map a.scToTorus = (F.map D.r ≫ e.hom) - F.map D.t := by
  let B := GroupScheme.baseChange (algebraBaseMap k K)
  let F := CommGroupScheme.baseChange (algebraBaseMap k K)
  let L := _root_.CategoryTheory.Over.pullback (algebraBaseMap k K)
  have P : IsPullback (B.map a.scInclusion).hom.hom
      (CommGroupScheme.groupHom (F.map a.scToTorus)).hom.hom
      (B.map (a.covering ≫ a.derivedInclusion)).hom.hom (B.map a.inclusion).hom.hom :=
    (subgroupIntersection_isPullback (a.covering ≫ a.derivedInclusion) a.inclusion).map L
  obtain ⟨y,hy⟩ := equation D K
  rw [Functor.map_comp] at P hy
  apply difference (R := F.obj R) (U := F.obj a.scTorus) (T := F.obj a.torus)
    hR.baseChange a.scPreimage_isTorus.baseChange
    (a.isCover.fieldBaseChange K) (B.map a.inclusion) (B.map a.scInclusion) _ P y
    (CommGroupScheme.groupHom (F.map D.r) ≫ B.map b.inclusion) _ _ hy g
  change (CommGroupScheme.groupHom (F.map D.r) ≫ B.map b.inclusion) ≫ _ =
    (CommGroupScheme.groupHom (F.map D.r) ≫ CommGroupScheme.groupHom e.hom) ≫ B.map a.inclusion
  rw [Category.assoc,Category.assoc]
  exact congrArg (fun f => CommGroupScheme.groupHom (F.map D.r) ≫ f) he

/-- Compare in the common fundamental group by killing the coroot term. -/
theorem square [IsSepClosure k K] (hG : IsConnectedReductive G) (hR : IsTorus R.toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj R)) :
    latticeProjection k K G hG a (torusLatticeHom k K D.t x) =
      latticeProjection k K G hG b (torusLatticeHom k K D.r x) := by
  let F := CommGroupScheme.baseChange (algebraBaseMap k K)
  have H := algebraicFundamentalGroupComparison k K G hG
  obtain ⟨g,e,he,hm⟩ := (H.1 b a).2.1
  obtain ⟨u,hu⟩ := factors D hR he
  have hz := latticeProjection_sc k K G hG a (x ≫ u)
  change latticeProjection k K G hG a ((x ≫ u) ≫ F.map a.scToTorus) = 0 at hz
  rw [Category.assoc,hu,Preadditive.comp_sub,← Category.assoc,map_sub,sub_eq_zero] at hz
  refine hz.symm.trans ?_
  change a.comparison K (chosenChoice k G hG) (a.projection K ((x ≫ F.map D.r) ≫ e.hom)) =
    b.comparison K (chosenChoice k G hG) (b.projection K (x ≫ F.map D.r))
  rw [← hm,← LinearMap.comp_apply,H.2.2 b a (chosenChoice k G hG)]

end Comparison

end PreimageLattice

/-- The actual torus maps satisfy all lattice identities for descent. -/
theorem preimageLattice : PreimageLatticeStatement.{u} := by
  intro k K _ _ _ _ G hG a b A R hR D
  let F := CommGroupScheme.baseChange (algebraBaseMap k K)
  refine ⟨?_,?_,PreimageLattice.square D hG hR⟩
  · intro n
    change (n ≫ F.map D.i) ≫ F.map D.r = 0
    rw [Category.assoc,← Functor.map_comp,D.ri,Functor.map_zero,comp_zero]
  · intro n
    change (n ≫ F.map D.i) ≫ F.map D.t = n ≫ F.map a.scToTorus
    rw [Category.assoc,← Functor.map_comp,D.ti]

end Langlands.Endoscopy.Cover
