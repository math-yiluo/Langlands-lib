import Langlands.Ngo.Local.ReducedLatticeAction
import Langlands.GroupScheme.Descent.CoproductTestDatum
import Langlands.GroupScheme.ConstantFinite

/-! # The discrete lattice acts on the reduced affine Springer fibre

The coproduct construction extends `Langlands.GroupScheme.ConstantFinite`
to a possibly infinite lattice using disjoint open covers of schemes.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local
namespace LatticeScheme

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Type u}

/-- The constant scheme over `S` indexed by `G`. -/
def space (S : Scheme.{u}) (G : Type u) : Over S :=
  Over.mk (Sigma.desc (fun _ : G => 𝟙 S))

/-- The summand labelled by `g`. -/
def sectionHom (S : Scheme.{u}) (g : G) : S ⟶ (space S G).left :=
  Sigma.ι (fun _ : G => S) g

@[reassoc (attr := simp)]
lemma sectionHom_hom (g : G) : sectionHom S g ≫ (space S G).hom = 𝟙 S :=
  Sigma.ι_comp_desc _ _

/-- The coproduct universal property in schemes. -/
def sectionsColimit (S : Scheme.{u}) (G : Type u) :
    IsColimit (Cofan.mk (space S G).left (sectionHom S (G := G))) :=
  coproductIsCoproduct _

/-- A constant point with arbitrary domain over `S`. -/
def point (Y : Over S) (g : G) : Y ⟶ space S G :=
  Over.homMk (Y.hom ≫ sectionHom S g) (by simp)

@[reassoc (attr := simp)]
lemma comp_point {Y Z : Over S} (f : Y ⟶ Z) (g : G) : f ≫ point Z g = point Y g := by
  apply Over.OverMorphism.ext
  change f.left ≫ Z.hom ≫ sectionHom S g = Y.hom ≫ sectionHom S g
  rw [← Category.assoc, Over.w]

/-- The inclusion of the `g`-copy of `Y` in the product. -/
def component (Y : Over S) (g : G) : Y ⟶ space S G ⊗ Y := lift (point Y g) (𝟙 Y)

/-- The product with `Y` is the coproduct of copies of `Y`, even on underlying schemes. -/
def componentsColimit (Y : Over S) (G : Type u) :
    IsColimit (Cofan.mk (space S G ⊗ Y).left (fun g : G => (component Y g).left)) := by
  have hp (g : G) : IsPullback (component Y g).left Y.hom
      (pullback.fst (space S G).hom Y.hom) (sectionHom S g) := by
    apply IsPullback.of_right _ _ (IsPullback.of_hasPullback (space S G).hom Y.hom).flip
    · change IsPullback (pullback.lift (Y.hom ≫ sectionHom S g) (𝟙 Y.left) (by simp) ≫
        pullback.snd (space S G).hom Y.hom) Y.hom Y.hom (sectionHom S g ≫ (space S G).hom)
      rw [pullback.lift_snd, sectionHom_hom]
      exact IsPullback.id_horiz _
    · exact pullback.lift_fst (Y.hom ≫ sectionHom S g) (𝟙 Y.left) (by simp)
  let c := pullback.fst (space S G).hom Y.hom
  have (g : G) : IsOpenImmersion (sectionHom S g) :=
    inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : G => S) g))
  have (g : G) : IsOpenImmersion (component Y g).left :=
    MorphismProperty.of_isPullback (hp g).flip inferInstance
  have hr (g : G) : Set.range (component Y g).left = c ⁻¹' Set.range (sectionHom S g) := by
    rw [← Scheme.Pullback.range_fst, ← (hp g).isoPullback_hom_fst]
    exact (hp g).isoPullback.hom.homeomorph.surjective.range_comp _
  apply Nonempty.some
  apply nonempty_isColimit_cofanMk_of
  · apply top_unique
    intro x _
    obtain ⟨⟨g, s⟩, hs⟩ := (sigmaMk (fun _ : G => S)).surjective (c x)
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨g, ?_⟩
    change x ∈ Set.range (component Y g).left
    rw [hr]
    exact ⟨s, (sigmaMk_mk (fun _ : G => S) g s).symm.trans hs⟩
  · intro i j hij
    apply TopologicalSpace.Opens.coe_disjoint.mp
    change Disjoint (Set.range (component Y i).left) (Set.range (component Y j).left)
    rw [hr, hr]
    exact (TopologicalSpace.Opens.coe_disjoint.mpr
      (disjoint_opensRange_sigmaι (fun _ : G => S) i j hij)).preimage c

lemma point_ext {Z : Over S} {a b : space S G ⟶ Z}
    (h : ∀ g, point (𝟙_ (Over S)) g ≫ a = point (𝟙_ (Over S)) g ≫ b) : a = b := by
  apply Over.OverMorphism.ext
  apply Cofan.IsColimit.hom_ext (sectionsColimit S G)
  intro g
  have e : (𝟙 S ≫ sectionHom S g) ≫ a.left = (𝟙 S ≫ sectionHom S g) ≫ b.left :=
    congrArg CommaMorphism.left (h g)
  rwa [Category.id_comp] at e

lemma component_ext {Y Z : Over S} {a b : space S G ⊗ Y ⟶ Z}
    (h : ∀ g, lift (point Y g) (𝟙 Y) ≫ a = lift (point Y g) (𝟙 Y) ≫ b) : a = b := by
  apply Over.OverMorphism.ext
  exact Cofan.IsColimit.hom_ext (componentsColimit Y G) _ _ fun g =>
    congrArg CommaMorphism.left (h g)

/-- Extend a family of morphisms on the summands. -/
def extend {Y Z : Over S} (a : G → (Y ⟶ Z)) : space S G ⊗ Y ⟶ Z :=
  Over.homMk (Cofan.IsColimit.desc (componentsColimit Y G) fun g => (a g).left) (by
    apply Cofan.IsColimit.hom_ext (componentsColimit Y G)
    intro g
    rw [← Category.assoc, Cofan.IsColimit.fac, Over.w]
    exact (Over.w (component Y g)).symm)

@[reassoc]
lemma lift_point_extend {Y Z W : Over S} (a : G → (Y ⟶ Z)) (g : G) (x : W ⟶ Y) :
    lift (point W g) x ≫ extend a = x ≫ a g := by
  have h : component Y g ≫ extend a = a g := by
    apply Over.OverMorphism.ext
    exact Cofan.IsColimit.fac (componentsColimit Y G) (fun i => (a i).left) g
  rw [← h, ← Category.assoc, component, comp_lift, comp_point, Category.comp_id]

/-- A map from the constant scheme obtained by specifying one section per label. -/
def onLabels (S : Scheme.{u}) (f : G → G) : space S G ⟶ space S G :=
  Over.homMk (Sigma.desc (fun i => sectionHom S (f i))) (by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, sectionHom_hom]
    exact (sectionHom_hom i).symm)

@[reassoc (attr := simp)]
lemma point_onLabels (Y : Over S) (f : G → G) (g : G) :
    point Y g ≫ onLabels S f = point Y (f g) := by
  apply Over.OverMorphism.ext
  change (Y.hom ≫ Sigma.ι (fun _ : G => S) g) ≫ Sigma.desc (fun i => sectionHom S (f i)) = _
  rw [Category.assoc, Sigma.ι_comp_desc]
  rfl

variable [Group G]

/-- Multiplication, specified by left translation on each copy of the second factor. -/
def product (S : Scheme.{u}) (G : Type u) [Group G] :
    space S G ⊗ space S G ⟶ space S G :=
  extend (fun g : G => onLabels S (g * ·))

@[reassoc (attr := simp)]
lemma point_product (Y : Over S) (g h : G) :
    lift (point Y g) (point Y h) ≫ product S G = point Y (g * h) := by
  rw [product, lift_point_extend, point_onLabels]

lemma extend_unit {Y : Over S} (a : G → (Y ⟶ Y)) (ha : a 1 = 𝟙 Y) :
    point (𝟙_ (Over S)) (1 : G) ▷ Y ≫ extend a = (λ_ Y).hom := by
  apply (cancel_epi (λ_ Y).inv).mp
  rw [show (λ_ Y).inv = lift (toUnit Y) (𝟙 Y) by
        apply CartesianMonoidalCategory.hom_ext <;> simp,
    lift_whiskerRight_assoc, comp_point, lift_point_extend, ha,
    lift_leftUnitor_hom, Category.id_comp]

lemma extend_assoc {Y : Over S} (a : G → (Y ⟶ Y))
    (ha : ∀ g h, a (g * h) = a h ≫ a g) :
    product S G ▷ Y ≫ extend a = (α_ (space S G) (space S G) Y).hom ≫
      space S G ◁ extend a ≫ extend a := by
  apply (cancel_epi (α_ (space S G) (space S G) Y).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply component_ext
  intro g
  apply component_ext
  intro h
  simp only [← Category.assoc (lift (point Y h) (𝟙 Y)) (lift _ _) _, comp_lift, comp_point,
    Category.comp_id,
    lift_lift_associator_inv_assoc, lift_whiskerRight_assoc, point_product,
    lift_point_extend, lift_whiskerLeft_assoc,
    ha, lift_point_extend_assoc, Category.id_comp]

/-- The group law on the coproduct, induced by the group on its labels. -/
instance groupObject (S : Scheme.{u}) (G : Type u) [Group G] :
    GrpObj (space S G) where
  one := point _ 1
  mul := product S G
  inv := onLabels S (·⁻¹)
  one_mul := by
    apply extend_unit (fun g : G => onLabels S (g * ·))
    apply point_ext
    intro g
    simp
  mul_one := by
    apply (cancel_epi (ρ_ (space S G)).inv).mp
    rw [show (ρ_ (space S G)).inv = lift (𝟙 _) (toUnit _) by
          apply CartesianMonoidalCategory.hom_ext <;> simp,
        lift_whiskerLeft_assoc, comp_point, lift_rightUnitor_hom]
    apply point_ext
    intro g
    rw [← Category.assoc, comp_lift, comp_point, Category.comp_id, point_product,
      mul_one]
  mul_assoc := by
    apply extend_assoc (fun g : G => onLabels S (g * ·))
    intro g h
    apply point_ext
    intro i
    simp [mul_assoc]
  left_inv := by
    apply point_ext
    intro g
    rw [← Category.assoc, comp_lift, Category.comp_id, point_onLabels, point_product,
      inv_mul_cancel, comp_point, comp_point]
  right_inv := by
    apply point_ext
    intro g
    rw [← Category.assoc, comp_lift, Category.comp_id, point_onLabels, point_product,
      mul_inv_cancel, comp_point, comp_point]

/-- The discrete constant group scheme. -/
abbrev group (S : Scheme.{u}) (G : Type u) [Group G] : GroupScheme S :=
  Grp.mk (space S G)

instance group_etale (S : Scheme.{u}) (G : Type u) [Group G] :
    Etale (group S G).X.hom :=
  IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun _ : G => inferInstanceAs (Etale (𝟙 S)))

/-- Values of multiplication on constant points. -/
lemma point_mul (Y : Over S) (g h : G) :
    (point Y g : Y ⟶ (group S G).X) * point Y h = point Y (g * h) :=
  point_product Y g h

/-- Over a connected test, the points of the discrete scheme are the labels. -/
def points (Y : Over S) [ConnectedSpace Y.left] : G ≃* (Y ⟶ (group S G).X) := by
  let l : G →* (Y ⟶ (group S G).X) :=
    { toFun := point Y
      map_one' := (comp_point (toUnit Y) (1 : G)).symm
      map_mul' := fun i j => (point_mul Y i j).symm }
  apply MulEquiv.ofBijective l
  constructor
  · intro i j h
    let X := fun _ : G => S
    let a : Descent.CoproductFactor X (l j).left :=
      ⟨i, Y.hom, congrArg CommaMorphism.left h⟩
    let b : Descent.CoproductFactor X (l j).left := ⟨j, Y.hom, rfl⟩
    exact congrArg Descent.CoproductFactor.index (Subsingleton.elim a b)
  · intro y
    let d := Descent.CoproductFactor.ofConnected (X := fun _ : G => S) y.left
    have he : d.map ≫ sectionHom S d.index = y.left := d.fac
    have h : d.map = Y.hom := by
      have hw := (congrArg (· ≫ (space S G).hom) he).trans (Over.w y)
      rwa [Category.assoc, sectionHom_hom, Category.comp_id] at hw
    exact ⟨d.index, Over.OverMorphism.ext (h ▸ he : Y.hom ≫ sectionHom S d.index = y.left)⟩

end LatticeScheme

namespace ReductionMaps

variable {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type v}
  {M : IndSchemePresentation F} (R : M.Reduction)

private theorem affineTest (X : Over (Spec k)) [IsAffine X.left] :
    ∃ A : CommAlgCat.{u} k, Nonempty (X ≅ (algSpec k).obj (op A)) := by
  let : X.left.Over (Spec k) := ⟨X.hom⟩
  exact ⟨CommAlgCat.of k Γ(X.left, ⊤), ⟨X.left.isoSpec.asOver (Spec k)⟩⟩

private theorem affine_ext {X Y : Over (Spec k)} {x y : X ⟶ Y}
    (h : ∀ (A : CommAlgCat.{u} k) (z : (algSpec k).obj (op A) ⟶ X), z ≫ x = z ≫ y) :
    x = y := by
  apply Over.OverMorphism.ext
  apply X.left.affineCover.hom_ext
  intro i
  let U := Over.mk (X.left.affineCover.f i ≫ X.hom)
  let a : U ⟶ X := Over.homMk (X.left.affineCover.f i)
  have : IsAffine U.left := inferInstanceAs (IsAffine (X.left.affineCover.X i))
  obtain ⟨A, ⟨e⟩⟩ := affineTest U
  have he : a ≫ x = a ≫ y := by
    apply (cancel_epi e.inv).mp
    rw [← Category.assoc, ← Category.assoc, h]
  exact congrArg CommaMorphism.left he

private theorem promote (M : IndSchemePresentation F) {A : CommAlgCat.{u} k} {n m : ℕ}
    (h : n ≤ m) (x : (algSpec k).obj (op A) ⟶ M.X n) :
    ∃ y, M.points m A y = M.points n A x := by
  induction h with
  | refl => exact ⟨x, rfl⟩
  | step _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨_, (M.compatible _ A y).trans hy⟩

/-- Equality of two points can be tested after restricting to affines
over an open cover. The two points need only a common stage. -/
private theorem local_eq (M : IndSchemePresentation F) {A : CommAlgCat.{u} k}
    (C : ((algSpec k).obj (op A)).left.OpenCover.{u}) (x y : F.obj A)
    (h : ∀ (i : C.I₀) (B : CommAlgCat.{u} k) (f : A ⟶ B)
      (z : ((algSpec k).obj (op B)).left ⟶ C.X i),
      z ≫ C.f i = ((algSpec k).map f.op).left → F.map f x = F.map f y) :
    x = y := by
  obtain ⟨n, a, rfl⟩ := M.exhaustive A x
  obtain ⟨m, b, rfl⟩ := M.exhaustive A y
  obtain ⟨a', ha⟩ := promote M (le_max_left n m) a
  obtain ⟨b', hb⟩ := promote M (le_max_right n m) b
  rw [← ha, ← hb] at h ⊢
  suffices a' = b' from congrArg (M.points _ A) this
  apply Over.OverMorphism.ext
  apply C.hom_ext
  intro i
  let T := (algSpec k).obj (op A)
  let U := Over.mk (C.f i ≫ T.hom)
  let j : U ⟶ T := Over.homMk (C.f i)
  suffices j ≫ a' = j ≫ b' from congrArg CommaMorphism.left this
  apply affine_ext
  intro B z
  obtain ⟨f, hf⟩ := (algSpec k).map_surjective (z ≫ j)
  have he := h i B f.unop z.left (congrArg CommaMorphism.left hf.symm)
  rw [M.natural, M.natural] at he
  rw [← Category.assoc, ← Category.assoc, ← hf]
  exact M.injective _ B he

variable (t : F ⟶ F)

private def Realizes {U : Over (Spec k)} (x y : U ⟶ R.X) : Prop :=
  ∀ (A : CommAlgCat.{u} k) (z : (algSpec k).obj (op A) ⟶ U),
    R.points A (z ≫ y) = t.app A (R.points A (z ≫ x))

private theorem affine_lift {U : Over (Spec k)} [IsAffine U.left] [IsReduced U.left]
    (x : U ⟶ R.X) : ∃ y, Realizes R t x y := by
  obtain ⟨A, ⟨e⟩⟩ := affineTest U
  let a := t.app A (R.points A (e.inv ≫ x))
  have h : M.InReduction A a := by
    obtain ⟨n, b, hb⟩ := M.exhaustive A a
    refine ⟨n, U, inferInstance, e.inv, e.hom ≫ b, ?_⟩
    rwa [e.inv_hom_id_assoc]
  obtain ⟨y, hy⟩ := (R.image A a).mpr h
  refine ⟨e.hom ≫ y, ?_⟩
  intro B z
  obtain ⟨f, hf⟩ := (algSpec k).map_surjective (z ≫ e.hom)
  have ht := congrArg (F.map f.unop) hy
  change F.map f.unop (R.points A y) =
    F.map f.unop (t.app A (R.points A (e.inv ≫ x))) at ht
  rw [R.natural, ← NatTrans.naturality_apply, R.natural] at ht
  simpa only [Quiver.Hom.op_unop, hf, Category.assoc, e.hom_inv_id_assoc] using ht

private theorem agree {U V W : Over (Spec k)} {x y : U ⟶ R.X} {x' y' : V ⟶ R.X}
    (hx : Realizes R t x y) (hx' : Realizes R t x' y')
    (a : W ⟶ U) (b : W ⟶ V) (h : a ≫ x = b ≫ x') : a ≫ y = b ≫ y' := by
  apply affine_ext
  intro A z
  apply R.injective
  rw [← Category.assoc, ← Category.assoc, hx, hx', Category.assoc, Category.assoc, h]

set_option maxHeartbeats 900000 in
/-- Restrict a natural endomorphism to the scheme representing the reduction.
The maps on reduced charts glue, and agreement can be checked on those
charts even for a test with nilpotents. -/
private theorem lift_map :
    ∃ y : R.X ⟶ R.X, ∀ (A : CommAlgCat.{u} k) (x : (algSpec k).obj (op A) ⟶ R.X),
      R.points A (x ≫ y) = t.app A (R.points A x) := by
  let C := R.X.left.affineCover
  let U (i : C.I₀) := Over.mk (C.f i ≫ R.X.hom)
  let j (i : C.I₀) : U i ⟶ R.X := Over.homMk (C.f i)
  have hr := R.reduced
  have (i : C.I₀) : IsAffine (U i).left := inferInstanceAs (IsAffine (R.X.left.affineCover.X i))
  have (i : C.I₀) : IsReduced (U i).left := isReduced_of_isOpenImmersion (C.f i)
  choose y hy using fun i => affine_lift R t (j i)
  let m (i : C.I₀) := (y i).left
  have hm (i l : C.I₀) : pullback.fst (C.f i) (C.f l) ≫ m i =
      pullback.snd (C.f i) (C.f l) ≫ m l := by
    let W := Over.mk (pullback.fst (C.f i) (C.f l) ≫ (U i).hom)
    let a : W ⟶ U i := Over.homMk (pullback.fst _ _)
    let b : W ⟶ U l := Over.homMk (pullback.snd (C.f i) (C.f l))
      (pullback.condition_assoc _).symm
    have h : a ≫ j i = b ≫ j l := Over.OverMorphism.ext pullback.condition
    exact congrArg CommaMorphism.left (agree R t (hy i) (hy l) a b h)
  let d := C.glueMorphisms m hm
  have hd (i) : C.f i ≫ d = m i := C.ι_glueMorphisms m hm i
  have hw : d ≫ R.X.hom = R.X.hom := by
    apply C.hom_ext
    intro i
    rw [← Category.assoc, hd]
    exact Over.w (y i)
  let g : R.X ⟶ R.X := Over.homMk d hw
  have hg (i) : j i ≫ g = y i := Over.OverMorphism.ext (hd i)
  refine ⟨g, ?_⟩
  intro A x
  apply local_eq M (C.pullback₁ x.left)
  intro i B f z hz
  change C.I₀ at i
  let a := (algSpec k).map f.op
  let b := z ≫ C.pullbackHom x.left i
  have hb : b ≫ C.f i = a.left ≫ x.left := by
    unfold b
    erw [Category.assoc, C.pullbackHom_map x.left i, ← Category.assoc, hz]
  let w : (algSpec k).obj (op B) ⟶ U i := Over.homMk b (by
    change b ≫ C.f i ≫ R.X.hom = _
    rw [← Category.assoc, hb, Category.assoc, Over.w, Over.w])
  have he : a ≫ x = w ≫ j i := Over.OverMorphism.ext hb.symm
  rw [R.natural, ← NatTrans.naturality_apply, R.natural]
  change R.points B (a ≫ x ≫ g) = t.app B (R.points B (a ≫ x))
  rw [← Category.assoc, he, Category.assoc, hg i]
  exact hy i B w

section Translation

variable {K : Type u} [Field K] {P : CommAlgCat.{u} K ⥤ CommGrpCat.{u+1}}
  {H : CommAlgCat.{u} K ⥤ Type (u+1)}
  (b : Picard.FunctorAction (k := CommRingCat.of K) P H)
  {Λ : Type u} [CommGroup Λ] (l : Λ →* P.obj (CommAlgCat.of K K))

private def baseMap (A : CommAlgCat.{u} K) : CommAlgCat.of K K ⟶ A :=
  CommAlgCat.ofHom (Algebra.ofId K A)

private def translation (i : Λ) : H ⟶ H where
  app A := TypeCat.ofHom ((b.action A).smul (P.map (baseMap A) (l i)))
  naturality A B f := by
    ext x
    have h : baseMap A ≫ f = baseMap B := CommAlgCat.hom_ext (AlgHom.ext (fun r => f.hom.commutes r))
    have he : P.map f (P.map (baseMap A) (l i)) = P.map (baseMap B) (l i) := by
      rw [← h, P.map_comp]
      rfl
    change (b.action B).smul (P.map (baseMap B) (l i)) (H.map f x) =
      H.map f ((b.action A).smul (P.map (baseMap A) (l i)) x)
    rw [b.map_smul, he]

set_option maxHeartbeats 1100000 in
private theorem action_maps {N : IndSchemePresentation (k := CommRingCat.of K) H}
    (D : N.Reduction) :
    ∃ d : Λ → (D.X ⟶ D.X), d 1 = 𝟙 D.X ∧ (∀ i j, d (i * j) = d j ≫ d i) ∧
      ∀ (A : CommAlgCat.{u} K) (i : Λ) (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ D.X),
        D.points A (x ≫ d i) = (b.action A).smul (P.map (baseMap A) (l i)) (D.points A x) := by
  choose d hd using fun i => lift_map D (translation b l i)
  refine ⟨d, ?_, ?_, fun A i x => hd i A x⟩
  · apply affine_ext
    intro A x
    apply D.injective
    rw [hd, Category.comp_id]
    let := b.action A
    change P.map (baseMap A) (l 1) • D.points A x = D.points A x
    rw [map_one, map_one, one_smul]
  · intro i j
    apply affine_ext
    intro A x
    apply D.injective
    rw [← Category.assoc, hd, hd, hd]
    let := b.action A
    change P.map (baseMap A) (l (i * j)) • D.points A x =
      P.map (baseMap A) (l i) • P.map (baseMap A) (l j) • D.points A x
    rw [map_mul, map_mul, mul_smul]

end Translation
end ReductionMaps

open LatticeScheme in
set_option maxHeartbeats 1000000 in
/-- The lattice acts on the reduction of the fibre, with the prescribed
effect on all affine tests. -/
theorem reducedLatticeAction : ReducedLatticeActionStatement.{u} := by
  intro k K _ _ _ G _ p b χ ε c a Λ _ l M R
  obtain ⟨d, h1, hmul, hd⟩ := ReductionMaps.action_maps (c.action a) l R
  let S := Spec (CommRingCat.of K)
  let T := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))
  have : ConnectedSpace T.left := inferInstanceAs (ConnectedSpace (PrimeSpectrum K))
  let act : SchemeAction (group S Λ) R.X :=
    { smul := extend d
      one_smul := extend_unit d h1
      mul_smul := extend_assoc d hmul }
  refine ⟨⟨group S Λ, group_etale _ _, points T, act, ?_⟩⟩
  intro A i x f
  change R.points A (lift ((algSpec _).map f.op ≫ point T i) x ≫ extend d) = _
  rw [comp_point, lift_point_extend]
  exact hd A i x

end Langlands.Ngo.Local
