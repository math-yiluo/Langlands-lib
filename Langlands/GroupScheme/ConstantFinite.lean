import Langlands.AbelianScheme.GroupScheme
import Langlands.AlgebraicGeometry.Morphisms.FiniteCoproduct
import Langlands.CategoryTheory.MonoidalActionMap
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Basic.Countable.Small

/-! # Constant finite group schemes and their left actions -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.ConstantFinite

set_option backward.isDefEq.respectTransparency false

variable {S T X : Scheme.{u}} {G : Type v} [Finite G]

/-- The constant scheme over `S` indexed by `G`. -/
def space (S : Scheme.{u}) (G : Type v) [Finite G] : Over S :=
  Over.mk (Sigma.desc (fun _ : G => 𝟙 S))

/-- The summand labelled by `g`. -/
def sectionHom (S : Scheme.{u}) (g : G) : S ⟶ (space S G).left :=
  Sigma.ι (fun _ : G => S) g

@[reassoc (attr := simp)]
lemma sectionHom_hom (g : G) : sectionHom S g ≫ (space S G).hom = 𝟙 S :=
  Sigma.ι_comp_desc _ _

/-- The coproduct universal property in schemes. -/
def sectionsColimit (S : Scheme.{u}) (G : Type v) [Finite G] :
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
def componentsColimit (Y : Over S) (G : Type v) [Finite G] :
    IsColimit (Cofan.mk (space S G ⊗ Y).left (fun g : G => (component Y g).left)) := by
  have hp (g : G) : IsPullback (component Y g).left Y.hom
      (pullback.fst (space S G).hom Y.hom) (sectionHom S g) := by
    apply IsPullback.of_right _ _ (IsPullback.of_hasPullback (space S G).hom Y.hom).flip
    · change IsPullback (pullback.lift (Y.hom ≫ sectionHom S g) (𝟙 Y.left) (by simp) ≫
        pullback.snd (space S G).hom Y.hom) Y.hom Y.hom (sectionHom S g ≫ (space S G).hom)
      rw [pullback.lift_snd, sectionHom_hom]
      exact IsPullback.id_horiz _
    · exact pullback.lift_fst (Y.hom ≫ sectionHom S g) (𝟙 Y.left) (by simp)
  apply Nonempty.some
  refine ((FinitaryExtensive.isVanKampen_finiteCoproducts (sectionsColimit S G))
    (Cofan.mk (space S G ⊗ Y).left (fun g : G => (component Y g).left))
    (Discrete.natTrans fun _ => Y.hom) (pullback.fst (space S G).hom Y.hom) ?_
    (NatTrans.Equifibered.of_discrete _)).mpr (fun g => hp g.as)
  ext g
  exact (hp g.as).w.symm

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
def product (S : Scheme.{u}) (G : Type v) [Finite G] [Group G] :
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

/-- The group law on the finite coproduct, induced by the group on its labels. -/
instance groupObject (S : Scheme.{u}) (G : Type v) [Finite G] [Group G] :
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

/-- The finite constant group scheme. -/
abbrev group (S : Scheme.{u}) (G : Type v) [Group G] [Finite G] : GroupScheme S :=
  Grp.mk (space S G)

instance group_etale (S : Scheme.{u}) (G : Type v) [Group G] [Finite G] :
    Etale (group S G).X.hom :=
  IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun _ : G => inferInstanceAs (Etale (𝟙 S)))

instance group_finite (S : Scheme.{u}) (G : Type v) [Group G] [Finite G] :
    IsFinite (group S G).X.hom := by
  have : IsProper (group S G).X.hom :=
    Langlands.AlgebraicGeometry.FiniteCoproduct.isProper_sigmaDesc (fun _ : G => S)
      (fun _ => 𝟙 S) (fun _ => inferInstance)
  have : LocallyQuasiFinite (group S G).X.hom :=
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyQuasiFinite)
      (fun _ : G => inferInstanceAs (LocallyQuasiFinite (𝟙 S)))
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

lemma point_one (Y : Over S) : point Y (1 : G) = (1 : Y ⟶ (group S G).X) :=
  (comp_point (toUnit Y) (1 : G)).symm

lemma point_inv (Y : Over S) (g : G) :
    (point Y g : Y ⟶ (group S G).X)⁻¹ = point Y g⁻¹ :=
  point_onLabels Y (·⁻¹) g

/-- Values of multiplication on constant points. -/
lemma point_mul (Y : Over S) (g h : G) :
    (point Y g : Y ⟶ (group S G).X) * point Y h = point Y (g * h) :=
  point_product Y g h

/-- A left action on the scheme `X` by morphisms over its specified base map. -/
structure Action (G : Type v) [Group G] {X S : Scheme.{u}} (f : X ⟶ S) where
  a : G → (X ⟶ X)
  comm : ∀ g, a g ≫ f = f
  one : a 1 = 𝟙 X
  mul : ∀ g h, a (g * h) = a h ≫ a g

namespace Action

variable {f : X ⟶ S} (A : Action G f)

/-- Each translation as an endomorphism in the slice. -/
def translate (g : G) : Over.mk f ⟶ Over.mk f := Over.homMk (A.a g) (A.comm g)

omit [Finite G] in
@[simp] lemma translate_one : A.translate 1 = 𝟙 _ := Over.OverMorphism.ext A.one

omit [Finite G] in
lemma translate_mul (g h : G) : A.translate (g * h) = A.translate h ≫ A.translate g :=
  Over.OverMorphism.ext (A.mul g h)

/-- The internal action on the given scheme over `S`. -/
abbrev modObj : ModObj (group S G).X (Over.mk f) where
  smul := extend A.translate
  one_smul := extend_unit A.translate A.translate_one
  mul_smul := extend_assoc A.translate A.translate_mul

/-- Acting by a constant point agrees with the given translation on every test. -/
lemma point_smul {Y : Over S} (g : G) (x : Y ⟶ Over.mk f) :
    letI := A.modObj
    (point Y g : Y ⟶ (group S G).X) • x = x ≫ A.translate g :=
  lift_point_extend A.translate g x

/-- The restriction of the action to the `g`-summand is precisely the original map. -/
lemma component_smul (g : G) :
    letI := A.modObj
    (component (Over.mk f) g).left ≫ (γ[(group S G).X, Over.mk f]).left = A.a g := by
  have h := lift_point_extend A.translate g (𝟙 (Over.mk f))
  rw [Category.id_comp] at h
  exact congrArg CommaMorphism.left h

/-- The graph with translation in the first projection. -/
def graph (g : G) : X ⟶ pullback f f :=
  pullback.lift (A.a g) (𝟙 X) (by rw [A.comm, Category.id_comp])

/-- The translated graphs exhibit the fibre square as a coproduct in schemes. -/
def GraphCoproduct : Prop :=
  Nonempty (IsColimit (Cofan.mk (pullback f f) A.graph))

lemma component_leftSMul (g : G) :
    letI := A.modObj
    (component (Over.mk f) g).left ≫ (ModObj.leftSMul (group S G).X (Over.mk f)).left =
      A.graph g := by
  let := A.modObj
  have h : component (Over.mk f) g ≫ ModObj.leftSMul (group S G).X (Over.mk f) =
      lift (A.translate g) (𝟙 _) := by
    rw [component, ModObj.lift_leftSMul, A.point_smul, Category.id_comp]
  exact congrArg CommaMorphism.left h

/-- The shear is the canonical comparison of the two coproducts. -/
theorem isIso_leftSMul (h : A.GraphCoproduct) :
    letI := A.modObj
    IsIso (ModObj.leftSMul (group S G).X (Over.mk f)) := by
  let := A.modObj
  let c := componentsColimit (Over.mk f) G
  let d := h.some
  let e := c.coconePointUniqueUpToIso d
  have he : (Over.forget S).map (ModObj.leftSMul (group S G).X (Over.mk f)) = e.hom := by
    apply Cofan.IsColimit.hom_ext c
    intro g
    exact (A.component_leftSMul g).trans (c.comp_coconePointUniqueUpToIso_hom d ⟨g⟩).symm
  have : IsIso ((Over.forget S).map (ModObj.leftSMul (group S G).X (Over.mk f))) := by
    rw [he]
    infer_instance
  exact isIso_of_reflects_iso _ (Over.forget S)

end Action

end Langlands.GroupScheme.ConstantFinite
