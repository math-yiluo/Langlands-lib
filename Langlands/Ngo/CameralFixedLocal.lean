import Langlands.Ngo.CameralFixedSheaf
import Langlands.AlgebraicGeometry.Picard.LineHom.AffineExtension
import Langlands.AlgebraicGeometry.Sites.EtaleFppfComparison
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-! # Framed affine tests for the sheaf of fixed families -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard.LineHom
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] {ρ : EtaleRightTorsor S D} [Group E] {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {δ : Q.ChangeOfGroup ρ θ} {T U V : Over S} {c : T ⟶ A.base.bundle}

namespace FixedSheaf

section Density

variable {B : Scheme.{u}}

private def aff (B : Scheme.{u}) : ObjectProperty (Over B) := fun T => IsAffine T.left

private theorem dense_aff (B : Scheme.{u}) : (aff B).ι.IsCoverDense (fppfTopology B) := by
  refine ⟨fun W => (fppfTopology B).superset_covering ?_ (affineCoverSieve_mem W)⟩
  intro T g hg
  obtain ⟨L, l, m, hL, rfl⟩ := isAffine_of_mem_affineCoverSieve hg
  exact (Sieve.coverByImage (aff B).ι W).downward_closed
    (Presieve.in_coverByImage _ (Y := ⟨L, hL⟩) m) l

private def framedAff (τ : EtaleRightTorsor B E) : ObjectProperty (Over B) :=
  fun W => IsAffine W.left ∧ Nonempty (τ.F.obj (op W))

private theorem dense_framed (τ : EtaleRightTorsor B E) :
    (framedAff τ).ι.IsCoverDense (fppfTopology B) := by
  constructor
  intro W
  obtain ⟨𝒰, h𝒰⟩ := (τ.pullback W.hom).locally_nonempty
  let L (i : 𝒰.I₀) := Over.mk (𝒰.f i ≫ W.hom)
  let a (i : 𝒰.I₀) : L i ⟶ W := Over.homMk (𝒰.f i) rfl
  have ha : Sieve.ofArrows L a ∈ fppfTopology B W := by
    apply Langlands.AlgebraicGeometry.Sites.etaleTopologyOver_le_fppfTopologyOver
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact 𝒰.mem_grothendieckTopology
  apply (fppfTopology B).transitive ha
  intro T g hg
  obtain ⟨_, l, _, ⟨i⟩, rfl⟩ := hg
  refine (fppfTopology B).superset_covering ?_ (affineCoverSieve_mem T)
  intro V h hh
  obtain ⟨M, b, d, hM, rfl⟩ := isAffine_of_mem_affineCoverSieve hh
  have hm : framedAff τ M := ⟨hM, (h𝒰 i).map (τ.F.map (d ≫ l).op)⟩
  change Sieve.coverByImage (framedAff τ).ι W ((b ≫ d) ≫ l ≫ a i)
  rw [Category.assoc]
  exact (Sieve.coverByImage (framedAff τ).ι W).downward_closed
    (Presieve.in_coverByImage _ (Y := ⟨M, hm⟩) (d ≫ l ≫ a i)) b

private def rep_of_affine {F : Langlands.AlgebraicGeometry.AlgebraicSpace.Presheaf B}
    (hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology B) F) (N : Over B)
    (e : ∀ L : Over B, IsAffine L.left → (L ⟶ N) ≃ F.obj (op L))
    (he : ∀ {L M : Over B} (hL : IsAffine L.left) (hM : IsAffine M.left) (g : M ⟶ L)
      (x : L ⟶ N), e M hM (g ≫ x) = F.map g.op (e L hL x)) : F.RepresentableBy N := by
  let := dense_aff B
  let i : (aff B).ι.op ⋙ (schemeYoneda B).obj N ≅ (aff B).ι.op ⋙ F := NatIso.ofComponents
    (fun W => (Equiv.ulift.trans (e W.unop.obj W.unop.property)).toIso) (by
      intro L M g
      apply ConcreteCategory.hom_ext
      intro x
      exact he L.unop.property M.unop.property g.unop.hom x.down)
  exact (Functor.RepresentableBy.equivUliftYonedaIso.{u+1} _ _).symm
    (Functor.IsCoverDense.presheafIso
      (ℱ := (GrothendieckTopology.uliftYoneda.{u+1} (fppfTopology B)).obj N)
      (ℱ' := ⟨F, hF⟩) i)

end Density

private theorem reframe_affine [IsAffine T.left] (δ : Q.ChangeOfGroup ρ θ)
    (c : T ⟶ A.base.bundle) (s : Q.F.obj (op T)) : Function.Bijective (reframe δ c) := by
  have e : (fun y => reframe δ c y) = fun y => (FixedChart.equiv δ s c).symm
      (FixedChart.equiv (.id ρ) (δ.map.app _ s) c y) := by
    funext y
    rw [← FixedChart.equiv_reframe, MulEquiv.symm_apply_apply]
  change Function.Bijective (fun y => reframe δ c y)
  rw [e]
  exact (FixedChart.equiv δ s c).symm.bijective.comp (FixedChart.equiv _ _ _).bijective

private theorem isIso_change (A : ToralTwist f ρ a) (δ : Q.ChangeOfGroup ρ θ) :
    IsIso (change A δ) := by
  let τ := Q.pullback A.base.bundle.hom
  let := dense_framed τ
  let ψ : (⟨functor A (.id ρ), isSheaf A (.id ρ)⟩ : FppfSheaf A.base.bundle.left) ⟶
      (⟨functor A δ, isSheaf A δ⟩ : FppfSheaf A.base.bundle.left) := ⟨change A δ⟩
  have i : IsIso (Functor.whiskerLeft (framedAff τ).ι.op ψ.hom) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro W
    apply (isIso_iff_bijective _).mpr
    let L := W.unop.obj
    have : IsAffine ((down A).obj L).left := W.unop.property.1
    exact (equiv δ (par L)).symm.bijective.comp
      ((reframe_affine δ (par L) W.unop.property.2.some).comp (equiv (.id ρ) (par L)).bijective)
  have := Functor.IsCoverDense.iso_of_restrict_iso ψ i
  exact (sheafToPresheaf _ _).map_isIso ψ

theorem reframe_bijective (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle) :
    Function.Bijective (reframe δ c) := by
  let L := Over.mk c.left
  let g := forgetPar c
  have h : g ≫ c = par L := Over.OverMorphism.ext (Category.id_comp _)
  have e : overParameter g h = 𝟙 L := Over.OverMorphism.ext rfl
  have h₁ (z : (functor A δ).obj (op L)) : equiv δ (par L) z = familyRes g h (equiv δ c z) := by
    refine Eq.trans ?_ (equiv_map g h z)
    apply congrArg
    rw [e]
    exact ((functor A δ).map_id_apply (op L) z).symm
  have h₂ (z : (functor A (.id ρ)).obj (op L)) :
      equiv (.id ρ) (par L) z = familyRes g h (equiv (.id ρ) c z) := by
    refine Eq.trans ?_ (equiv_map g h z)
    apply congrArg
    rw [e]
    exact ((functor A (.id ρ)).map_id_apply (op L) z).symm
  have hc (z : (functor A (.id ρ)).obj (op L)) :
      equiv δ c ((change A δ).app (op L) z) = reframe δ c (equiv (.id ρ) c z) := by
    have hinj : Function.Injective (familyRes (δ := δ) g h) := by
      intro x y
      obtain ⟨x, rfl⟩ := (equiv δ c).surjective x
      obtain ⟨y, rfl⟩ := (equiv δ c).surjective y
      rw [← h₁, ← h₁]
      exact fun a => congrArg _ ((equiv δ (par L)).injective a)
    apply hinj
    rw [← h₁]
    change equiv δ (par L) ((equiv δ (par L)).symm (reframe δ _ (equiv (.id ρ) (par L) z))) = _
    rw [Equiv.apply_symm_apply, h₂]
    rfl
  let := isIso_change A δ
  have hb := (isIso_iff_bijective ((change A δ).app (op L))).mp inferInstance
  have eq : (fun y => reframe δ c y) = fun y => equiv δ c
      ((change A δ).app (op L) ((equiv (.id ρ) c).symm y)) := by
    funext y
    rw [hc, Equiv.apply_symm_apply]
  change Function.Bijective (fun y => reframe δ c y)
  rw [eq]
  exact (equiv δ c).bijective.comp (hb.comp (equiv (.id ρ) c).symm.bijective)

section Split

open FixedChart

private def affineIso {R : CommRingCat.{u}} (W : Over (Spec R)) [IsAffine W.left] :
    W ≅ (algSpec R).obj ((algΓ R).obj W) :=
  Over.isoMk W.left.isoSpec (by
    change W.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ W.hom.appTop) = W.hom
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id])

variable (M : FixedModel k P)

private def splitEquiv (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle) [IsAffine T.left] :
    families A (.id ρ) c ≃ (Over.mk (param s c) ⟶ M.group.toGrp.X) := by
  let e := Equiv.ofBijective (M.pointsIso.inv.app (test s c))
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)
  let : IsAffine (Over.mk (param s c)).left := inferInstanceAs (IsAffine T.left)
  let i := affineIso (Over.mk (param s c))
  exact (FixedChart.equiv (.id ρ) s c).toEquiv.trans (e.trans
    ⟨fun y => i.hom ≫ y, fun y => i.inv ≫ y, by intro y; simp, by intro y; simp⟩)

private theorem split_natural {s : ρ.F.obj (op T)} {t : ρ.F.obj (op U)}
    {b : U ⟶ A.base.bundle} [IsAffine T.left] [IsAffine U.left]
    (g : U ⟶ T) (hs : ρ.F.map g.op s = t) (hc : g ≫ c = b)
    (l : Over.mk (param t b) ⟶ Over.mk (param s c)) (hl : l.left = g.left)
    (y : families A (.id ρ) c) :
    splitEquiv M t b (familyRes g hc y) = l ≫ splitEquiv M s c y := by
  subst t b
  let t := ρ.F.map g.op s
  let b := g ≫ c
  let f := testMap (s := s) (c := c) g rfl rfl
  let u := FixedChart.equiv (.id ρ) s c y
  have e : M.pointsIso.inv.app (test t b) (FixedChart.equiv (.id ρ) t b (familyRes g rfl y)) =
      (algSpec _).map f.op ≫ M.pointsIso.inv.app (test s c) u := by
    rw [FixedChart.equiv_naturality (s := s) g rfl rfl]
    exact NatTrans.naturality_apply M.pointsIso.inv f u
  let : IsAffine (Over.mk (param s c)).left := inferInstanceAs (IsAffine T.left)
  let : IsAffine (Over.mk (param t b)).left := inferInstanceAs (IsAffine U.left)
  have he : (affineIso (Over.mk (param t b))).hom ≫ (algSpec _).map f.op =
      l ≫ (affineIso (Over.mk (param s c))).hom := by
    apply Over.OverMorphism.ext
    change U.left.toSpecΓ ≫ Spec.map g.left.appTop = l.left ≫ T.left.toSpecΓ
    rw [hl]
    exact (Scheme.toSpecΓ_naturality g.left).symm
  change (affineIso (Over.mk (param t b))).hom ≫
      M.pointsIso.inv.app (test t b) (FixedChart.equiv (.id ρ) t b (familyRes g rfl y)) = _
  rw [e, ← Category.assoc, he, Category.assoc]
  rfl

end Split

section Local

open FixedChart

variable (M : FixedModel k P) {W : Over A.base.bundle.left}
  (s : ρ.F.obj (op ((down A).obj W)))

private abbrev below (W : Over A.base.bundle.left) (L : Over W.left) :
    (Over.map W.hom).obj L ⟶ W := Over.homMk L.hom rfl

private def sectionAt (L : Over W.left) := ρ.F.map ((down A).map (below W L)).op s

private theorem sectionAt_nat {L N : Over W.left} (g : N ⟶ L) :
    ρ.F.map ((down A).map ((Over.map W.hom).map g)).op (sectionAt s L) = sectionAt s N := by
  have e : (Over.map W.hom).map g ≫ below W L = below W N := Over.OverMorphism.ext (Over.w g)
  unfold sectionAt
  rw [← frame_map, ← Functor.map_comp, e]

private def paramIso (L : Over W.left) :
    (Over.map (param s (par W))).obj L ≅
      Over.mk (param (sectionAt s L) (par ((Over.map W.hom).obj L))) :=
  Over.isoMk (Iso.refl L.left) (by
    have e := param_pre s (par W) ((down A).map (below W L))
    rw [par_w] at e
    exact (Category.id_comp _).trans e)

abbrev localGroup : Over W.left :=
  (Over.pullback (param s (par W))).obj M.group.toGrp.X

private def affinePoint (L : Over W.left) [IsAffine L.left] :
    (functor A (.id ρ)).obj (op ((Over.map W.hom).obj L)) ≃ (L ⟶ localGroup M s) := by
  let c := par ((Over.map W.hom).obj L)
  let : IsAffine ((down A).obj ((Over.map W.hom).obj L)).left := inferInstanceAs (IsAffine L.left)
  let i := paramIso s L
  let m : (Over.mk (param (sectionAt s L) c) ⟶ M.group.toGrp.X) ≃
      ((Over.map (param s (par W))).obj L ⟶ M.group.toGrp.X) :=
    ⟨fun y => i.hom ≫ y, fun y => i.inv ≫ y, by intro y; simp, by intro y; simp⟩
  exact (FixedSheaf.equiv (.id ρ) c).trans ((splitEquiv M (sectionAt s L) c).trans
    (m.trans ((Over.mapPullbackAdj (param s (par W))).homEquiv L M.group.toGrp.X)))

private theorem affinePoint_nat {L N : Over W.left} [IsAffine L.left] [IsAffine N.left]
    (g : N ⟶ L) (y : (functor A (.id ρ)).obj (op ((Over.map W.hom).obj L))) :
    affinePoint M s N ((functor A (.id ρ)).map ((Over.map W.hom).map g).op y) =
      g ≫ affinePoint M s L y := by
  let k := (Over.map W.hom).map g
  let l := (down A).map k
  let c := par ((Over.map W.hom).obj L)
  let b := par ((Over.map W.hom).obj N)
  let i := paramIso s L
  let j := paramIso s N
  let d := (Over.map (param s (par W))).map g
  let a := j.inv ≫ d ≫ i.hom
  have ha : a.left = l.left := by
    change 𝟙 N.left ≫ g.left ≫ 𝟙 L.left = g.left
    simp
  let : IsAffine ((down A).obj ((Over.map W.hom).obj L)).left := inferInstanceAs (IsAffine L.left)
  let : IsAffine ((down A).obj ((Over.map W.hom).obj N)).left := inferInstanceAs (IsAffine N.left)
  let e := Over.mapPullbackAdj (param s (par W))
  let z := FixedSheaf.equiv (.id ρ) c y
  change e.homEquiv N M.group.toGrp.X (j.hom ≫ splitEquiv M (sectionAt s N) b
      (FixedSheaf.equiv (.id ρ) b ((functor A (.id ρ)).map (overParameter l (par_w k)).op y))) =
    g ≫ e.homEquiv L M.group.toGrp.X (i.hom ≫ splitEquiv M (sectionAt s L) c z)
  rw [equiv_map l (par_w k), split_natural M l (sectionAt_nat s g) (par_w k) a ha,
    ← Adjunction.homEquiv_naturality_left]
  dsimp only [a]
  rw [← Category.assoc, ← Category.assoc, j.hom_inv_id, Category.id_comp, Category.assoc]

/-- The split fixed group, pulled back in the coordinates of a section,
represents the fixed families over the section's domain. -/
def framed : ((Over.map W.hom).op ⋙ functor A (.id ρ)).RepresentableBy (localGroup M s) := by
  have hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology W.left)
      ((Over.map W.hom).op ⋙ functor A (.id ρ)) :=
    ((Scheme.fppfTopology.overMapPullback (Type (u + 1)) W.hom).obj
      ⟨functor A (.id ρ), isSheaf A (.id ρ)⟩).property
  refine rep_of_affine hF _ (fun L h => (affinePoint M s L).symm) ?_
  intro L N hL hN g x
  apply (affinePoint M s N).injective
  rw [Equiv.apply_symm_apply]
  refine Eq.trans ?_ (affinePoint_nat M s g ((affinePoint M s L).symm x)).symm
  rw [Equiv.apply_symm_apply]

end Local

end FixedSheaf
end Langlands.Ngo.Cameral
