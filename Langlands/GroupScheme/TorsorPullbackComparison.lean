import Langlands.GroupScheme.TorsorChangeGroup
import Langlands.GroupScheme.Descent.Data

/-! # Restriction of torsor points and comparison of iterated pullbacks -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory CategoryTheory.Functor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S T U : Scheme.{u}} {G : GroupScheme S} (P : FppfTorsor G)

/-- A point of the pullback is a point over the composite test scheme. -/
def pullbackPointsEquiv (b : T ⟶ S) (Z : Over T) :
    (Z ⟶ (P.pullback b).X) ≃ ((Over.map b).obj Z ⟶ P.X) :=
  ((Over.mapPullbackAdj b).homEquiv Z P.X).symm

@[simp] lemma pullbackPointsEquiv_left (b : T ⟶ S) (Z : Over T) (x : Z ⟶ (P.pullback b).X) :
    (P.pullbackPointsEquiv b Z x).left = x.left ≫ Limits.pullback.fst P.X.hom b := rfl

lemma pullbackPointsEquiv_naturality (b : T ⟶ S) {Z W : Over T}
    (t : W ⟶ Z) (x : Z ⟶ (P.pullback b).X) :
    P.pullbackPointsEquiv b W (t ≫ x) = (Over.map b).map t ≫ P.pullbackPointsEquiv b Z x :=
  (Over.mapPullbackAdj b).homEquiv_naturality_left_symm _ _

lemma pullbackPointsEquiv_map (b : T ⟶ S) {Q : FppfTorsor G} (a : Hom P Q)
    {Z : Over T} (x : Z ⟶ (P.pullback b).X) :
    Q.pullbackPointsEquiv b Z (x ≫ (a.pullback b).iso.hom) =
      P.pullbackPointsEquiv b Z x ≫ a.iso.hom :=
  (Over.mapPullbackAdj b).homEquiv_naturality_right_symm _ _

/-- Pulling a left action back and then evaluating agrees with acting on the
corresponding points of the original schemes. -/
lemma pullbackPointsEquiv_smul (b : T ⟶ S) (Z : Over T)
    (g : Z ⟶ ((baseChange b).obj G).X) (x : Z ⟶ (P.pullback b).X) :
    P.pullbackPointsEquiv b Z (g • x) = baseChangePointsEquiv b G Z g • P.pullbackPointsEquiv b Z x := by
  let F := Over.pullback b
  let g' : Z ⟶ F.obj G.X := g
  let x' : Z ⟶ F.obj P.X := x
  change ((Over.mapPullbackAdj b).homEquiv Z P.X).symm
    (lift g' x' ≫ LaxMonoidal.μ F G.X P.X ≫ F.map γ[G.X, P.X]) =
    lift (baseChangePointsEquiv b G Z g) (P.pullbackPointsEquiv b Z x) ≫ γ[G.X, P.X]
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc, Monoidal.μ_fst,
      lift_fst, lift_fst]
    rfl
  · rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc, Monoidal.μ_snd,
      lift_snd, lift_snd]
    rfl

/-- Identity pullback on the underlying scheme. -/
def pullbackIdIso : (P.pullback (𝟙 S)).X ≅ P.X := Over.pullbackId.app P.X

@[simp] lemma pullbackIdIso_hom_left :
    P.pullbackIdIso.hom.left = Limits.pullback.fst P.X.hom (𝟙 S) := by
  simp [pullbackIdIso, Over.pullbackId, conjugateIsoEquiv]
  rfl

lemma pullbackPointsEquiv_id (Z : Over S) (x : Z ⟶ (P.pullback (𝟙 S)).X) :
    (Over.mapId S).inv.app Z ≫ P.pullbackPointsEquiv (𝟙 S) Z x =
      x ≫ P.pullbackIdIso.hom := by
  apply Over.OverMorphism.ext
  simp

/-- Identity comparison over the usual group identity comparison. -/
def pullbackId : Hom ((P.pullback (𝟙 S)).changeGroup (baseChangeIdIso G)) P where
  iso := P.pullbackIdIso
  equivariant := by
    intro Z g x
    rw [changeGroup_smul]
    let x' : Z ⟶ (P.pullback (𝟙 S)).X := x
    change ((g ≫ (baseChangeIdIso G).inv.hom.hom) • x') ≫ P.pullbackIdIso.hom =
      g • (x' ≫ P.pullbackIdIso.hom)
    rw [← pullbackPointsEquiv_id, pullbackPointsEquiv_smul, ModObj.comp_smul,
      baseChangePointsEquiv_id, pullbackPointsEquiv_id, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

variable (f : T ⟶ S) (q : U ⟶ T)

/-- Compositional comparison on the underlying scheme. -/
def pullbackCompIso : ((P.pullback f).pullback q).X ≅ (P.pullback (q ≫ f)).X :=
  (Over.pullbackComp q f).symm.app P.X

@[reassoc (attr := simp)] lemma pullbackCompIso_hom_fst :
    (P.pullbackCompIso f q).hom.left ≫ Limits.pullback.fst P.X.hom (q ≫ f) =
      Limits.pullback.fst (P.pullback f).X.hom q ≫ Limits.pullback.fst P.X.hom f := by
  change ((Over.pullbackComp q f).inv.app P.X).left ≫ Limits.pullback.fst P.X.hom (q ≫ f) =
    Limits.pullback.fst (Limits.pullback.snd P.X.hom f) q ≫ Limits.pullback.fst P.X.hom f
  simp [Over.pullbackComp, conjugateIsoEquiv, Adjunction.comp_counit_app]

/-- The direct and the iterated point equivalences differ only by the test comparison. -/
lemma pullbackPointsEquiv_comp (Z : Over U) (x : Z ⟶ ((P.pullback f).pullback q).X) :
    P.pullbackPointsEquiv f ((Over.map q).obj Z) ((P.pullback f).pullbackPointsEquiv q Z x) =
      (Over.mapComp q f).inv.app Z ≫ P.pullbackPointsEquiv (q ≫ f) Z
        (x ≫ (P.pullbackCompIso f q).hom) := by
  apply Over.OverMorphism.ext
  simp
  exact (Category.assoc _ _ _).trans
    ((congrArg (x.left ≫ ·) (P.pullbackCompIso_hom_fst f q).symm).trans
      (Category.assoc _ _ _).symm)

/-- Compare iterated restriction with restriction along any specified composite,
using the group comparison of Čech descent. -/
def pullbackComparison (r : U ⟶ S) (h : q ≫ f = r) :
    Hom (((P.pullback f).pullback q).changeGroup (Descent.pullbackComparison f q r h G))
      (P.pullback r) := by
  subst r
  refine ⟨P.pullbackCompIso f q, ?_⟩
  intro Z g x
  rw [changeGroup_smul]
  let x' : Z ⟶ ((P.pullback f).pullback q).X := x
  let g' : Z ⟶ ((baseChange q).obj ((baseChange f).obj G)).X :=
    g ≫ (Descent.pullbackComparison f q (q ≫ f) rfl G).inv.hom.hom
  change (g' • x') ≫ (P.pullbackCompIso f q).hom =
    g • (x' ≫ (P.pullbackCompIso f q).hom)
  have hg : g' ≫ (baseChangeCompIso f q G).inv.hom.hom = g := by
    simp [g', Descent.pullbackComparison, ← Grp.comp_hom_hom]
  apply (P.pullbackPointsEquiv (q ≫ f) Z).injective
  apply (cancel_epi ((Over.mapComp q f).inv.app Z)).mp
  rw [← pullbackPointsEquiv_comp, pullbackPointsEquiv_smul, pullbackPointsEquiv_smul,
    baseChangePointsEquiv_base_comp, hg, pullbackPointsEquiv_comp, pullbackPointsEquiv_smul,
    ModObj.comp_smul]

@[simp] lemma pullbackId_hom_left :
    P.pullbackId.iso.hom.left = Limits.pullback.fst P.X.hom (𝟙 S) :=
  P.pullbackIdIso_hom_left

@[reassoc (attr := simp)] lemma pullbackComparison_hom_fst (r : U ⟶ S) (h : q ≫ f = r) :
    (P.pullbackComparison f q r h).iso.hom.left ≫ Limits.pullback.fst P.X.hom r =
      Limits.pullback.fst (P.pullback f).X.hom q ≫ Limits.pullback.fst P.X.hom f := by
  subst r
  exact P.pullbackCompIso_hom_fst f q

@[reassoc (attr := simp)] lemma pullbackComparison_inv_fst (r : U ⟶ S) (h : q ≫ f = r) :
    (P.pullbackComparison f q r h).iso.inv.left ≫
      Limits.pullback.fst (P.pullback f).X.hom q ≫ Limits.pullback.fst P.X.hom f =
      Limits.pullback.fst P.X.hom r := by
  let e := (Over.forget U).mapIso (P.pullbackComparison f q r h).iso
  exact (congrArg (e.inv ≫ ·) (P.pullbackComparison_hom_fst f q r h).symm).trans
    (e.inv_hom_id_assoc (Limits.pullback.fst P.X.hom r))

/-- The identity comparison is natural in the torsor. -/
def pullbackIdNatIso (G : GroupScheme S) :
    pullbackFunctor G (𝟙 S) ⋙ changeGroupFunctor (baseChangeIdIso G) ≅ 𝟭 (FppfTorsor G) :=
  NatIso.ofComponents (fun P => (Groupoid.isoEquivHom _ _).symm P.pullbackId) (by
    intro P Q a
    apply Hom.ext
    apply Iso.ext
    exact Over.pullbackId.hom.naturality a.iso.hom)

/-- Comparison with a given composite is natural on the groupoid of torsors. -/
def pullbackComparisonNatIso (G : GroupScheme S) (r : U ⟶ S) (h : q ≫ f = r) :
    pullbackFunctor G f ⋙ pullbackFunctor ((baseChange f).obj G) q ⋙
      changeGroupFunctor (Descent.pullbackComparison f q r h G) ≅ pullbackFunctor G r := by
  refine NatIso.ofComponents (fun P =>
    (Groupoid.isoEquivHom _ _).symm (P.pullbackComparison f q r h)) ?_
  intro P Q a
  subst r
  apply Hom.ext
  apply Iso.ext
  exact (Over.pullbackComp q f).inv.naturality a.iso.hom

end Langlands.GroupScheme.FppfTorsor
