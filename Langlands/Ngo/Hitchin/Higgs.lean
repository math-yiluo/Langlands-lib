import Langlands.Ngo.Hitchin.Bun
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Higgs pairs and their characteristic section

Ngô, §§4.2.1–4.2.3. Use left torsors and equivariant maps into the
line-bundle twist of the adjoint representation. All constructions take
place on schemes, including the product with an arbitrary test scheme.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.MonoidalActionMap

namespace Langlands.Ngo.Hitchin

variable {Y Y' : Scheme.{u}} (G : GroupScheme Y) (V : Over Y) [ModObj G.X V]

/-- A bundle with a field, in the quotient stack description of §4.2.2. -/
structure HiggsPair where
  bundle : FppfTorsor G
  fieldMap : bundle.EquivariantMap V

namespace HiggsPair

variable {G V} (P Q : HiggsPair G V)

/-- Arrows preserve the field as a map on the torsor. -/
@[ext] structure Hom where
  bundleMap : P.bundle ⟶ Q.bundle
  comm : bundleMap.iso.hom ≫ Q.fieldMap.hom = P.fieldMap.hom

variable {P Q}

instance : Groupoid (HiggsPair G V) where
  Hom := Hom
  id P := ⟨𝟙 P.bundle, Category.id_comp _⟩
  comp f g := ⟨f.bundleMap ≫ g.bundleMap, by
    change (f.bundleMap.iso.hom ≫ g.bundleMap.iso.hom) ≫ _ = _
    rw [Category.assoc, g.comm, f.comm]⟩
  inv f := ⟨Groupoid.inv f.bundleMap, by
    change f.bundleMap.iso.inv ≫ _ = _
    rw [← f.comm, Iso.inv_hom_id_assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)
  inv_comp f := Hom.ext (Groupoid.inv_comp _)
  comp_inv f := Hom.ext (Groupoid.comp_inv _)

/-- The forgetful functor to the groupoid of bundles. -/
def forget (G : GroupScheme Y) (V : Over Y) [ModObj G.X V] : HiggsPair G V ⥤ FppfTorsor G where
  obj P := P.bundle
  map f := f.bundleMap

variable {C : Over Y} (χ : V ⟶ C)

/-- Invariance of a morphism such as the twisted Chevalley morphism. -/
def Invariant (G : GroupScheme Y) {V : Over Y} [ModObj G.X V] (χ : V ⟶ C) : Prop :=
  γ[G.X, V] ≫ χ = snd G.X V ≫ χ

theorem Invariant.on_points (h : Invariant G χ) {Z : Over Y} (g : Z ⟶ G.X) (x : Z ⟶ V) :
    (g • x) ≫ χ = x ≫ χ := by
  change (lift g x ≫ γ[G.X, V]) ≫ χ = _
  rw [Category.assoc, show γ[G.X, V] ≫ χ = _ from h, lift_snd_assoc]

variable (P) (h : Invariant G χ)

include h in
theorem exists_characteristic :
    ∃ a : Y ⟶ C.left, P.bundle.X.hom ≫ a = (P.fieldMap.hom ≫ χ).left ∧ a ≫ C.hom = 𝟙 Y := by
  apply exists_section_of_forall_eq (P.fieldMap.hom ≫ χ)
  intro Z x y
  obtain ⟨g, rfl, _⟩ := P.bundle.simplyTransitive x y
  rw [← Category.assoc, ← Category.assoc, P.fieldMap.equivariant, h.on_points χ]

/-- The invariant descends uniquely along the fppf projection. -/
def characteristic : Y ⟶ C.left := (P.exists_characteristic χ h).choose

@[reassoc (attr := simp)]
theorem characteristic_fac : P.bundle.X.hom ≫ P.characteristic χ h = (P.fieldMap.hom ≫ χ).left :=
  (P.exists_characteristic χ h).choose_spec.1

@[reassoc (attr := simp)]
theorem characteristic_section : P.characteristic χ h ≫ C.hom = 𝟙 Y :=
  (P.exists_characteristic χ h).choose_spec.2

variable {P}

theorem characteristic_eq (e : P ⟶ Q) : P.characteristic χ h = Q.characteristic χ h := by
  rw [← cancel_epi P.bundle.X.hom, characteristic_fac, ← Over.w e.bundleMap.iso.hom,
    Category.assoc, characteristic_fac, ← Over.comp_left, ← Category.assoc, e.comm]

attribute [local instance] mappedModObj

variable (b : Y' ⟶ Y)

/-- Pull the action back together with its group scheme. -/
scoped instance baseChangedAction (G : GroupScheme Y) (V : Over Y) [ModObj G.X V] :
    ModObj ((baseChange b).obj G).X ((Over.pullback b).obj V) :=
  mappedModObj (Over.pullback b) G.X V

/-- Invariance is preserved on pulling back the action to a new scheme. -/
theorem Invariant.pullback (hχ : Invariant G χ) :
    Invariant ((baseChange b).obj G) ((Over.pullback b).map χ) := by
  let F := Over.pullback b
  change (Functor.LaxMonoidal.μ F G.X V ≫ F.map γ[G.X, V]) ≫ F.map χ =
    snd (F.obj G.X) (F.obj V) ≫ F.map χ
  rw [Category.assoc, ← F.map_comp, show γ[G.X, V] ≫ χ = _ from hχ, F.map_comp]
  simp

/-- Pullback of pairs along a map of schemes. -/
def pullback (P : HiggsPair G V) :
    HiggsPair ((baseChange b).obj G) ((Over.pullback b).obj V) where
  bundle := P.bundle.pullback b
  fieldMap := ⟨(Over.pullback b).map P.fieldMap.hom, by
    intro Z g x
    let f : (P.bundle.pullback b).X ⟶ (Over.pullback b).obj V :=
      (Over.pullback b).map P.fieldMap.hom
    have : IsModHom ((baseChange b).obj G).X f :=
      FppfTorsor.isModHom_pullback (G := G) b P.fieldMap.hom
    exact IsModHom.map_smul f g x⟩

/-- The pullback functor preserves the equivariant bundle isomorphisms
compatible with the fields. -/
def pullbackFunctor (G : GroupScheme Y) (V : Over Y) [ModObj G.X V] :
    HiggsPair G V ⥤ HiggsPair ((baseChange b).obj G) ((Over.pullback b).obj V) where
  obj P := P.pullback b
  map e := ⟨(FppfTorsor.pullbackFunctor G b).map e.bundleMap, by
    change (Over.pullback b).map e.bundleMap.iso.hom ≫ (Over.pullback b).map _ =
      (Over.pullback b).map _
    rw [← Functor.map_comp, e.comm]⟩
  map_id _ := Hom.ext ((FppfTorsor.pullbackFunctor G b).map_id _)
  map_comp _ _ := Hom.ext ((FppfTorsor.pullbackFunctor G b).map_comp _ _)

open CategoryTheory.Limits in
theorem characteristic_pullback (P : HiggsPair G V) :
    (P.pullback b).characteristic ((Over.pullback b).map χ) (h.pullback χ b) ≫
      pullback.fst C.hom b = b ≫ P.characteristic χ h := by
  rw [← cancel_epi (P.pullback b).bundle.X.hom, ← Category.assoc, characteristic_fac]
  change ((Over.pullback b).map P.fieldMap.hom ≫ (Over.pullback b).map χ).left ≫ _ =
    pullback.snd P.bundle.X.hom b ≫ b ≫ _
  rw [← Functor.map_comp, ← Category.assoc, ← pullback.condition, Category.assoc,
    characteristic_fac]
  simp

end HiggsPair

section Family

open scoped HiggsPair
open CategoryTheory.Limits

variable {B : Scheme.{u}} (X : Over B) (G : GroupScheme X.left)
  (V : Over X.left) [ModObj G.X V] (S : Over B)

/-- The groupoid of Higgs pairs over a test scheme, for the coefficient
scheme `V` on the curve equipped with its group action. -/
abbrev Higgs := HiggsPair (familyGroup X G S) ((Over.pullback (family X S).hom).obj V)

/-- Forgetting the field keeps the bundle on the same curve family. -/
def forgetField : Higgs X G V S ⥤ Bun X G S :=
  HiggsPair.forget _ _

variable {G V S} {C : Over X.left} (χ : V ⟶ C) (h : HiggsPair.Invariant G χ)

/-- The characteristic parameter obtained from the section of the pulled-back
coefficient scheme on the family. -/
def characteristicParameter (P : Higgs X G V S) : Parameter X C S :=
  let b := (family X S).hom
  let a := P.characteristic ((Over.pullback b).map χ) (h.pullback χ b)
  Over.homMk (a ≫ pullback.fst C.hom b) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (a ≫ ((Over.pullback b).obj C).hom) ≫ b = b
    rw [HiggsPair.characteristic_section, Category.id_comp])

theorem characteristicParameter_eq {P Q : Higgs X G V S} (e : P ⟶ Q) :
    characteristicParameter X χ h P = characteristicParameter X χ h Q := by
  apply Over.OverMorphism.ext
  exact congrArg (fun a => a ≫ pullback.fst C.hom (family X S).hom)
    (HiggsPair.characteristic_eq ((Over.pullback (family X S).hom).map χ)
      (h.pullback χ (family X S).hom) e)

/-- On each fibre the characteristic map is a functor to the discrete
groupoid of sections. -/
def characteristicFunctor (S : Over B) : Higgs X G V S ⥤ Discrete (Parameter X C S) where
  obj P := ⟨characteristicParameter X χ h P⟩
  map e := eqToHom (congrArg Discrete.mk (characteristicParameter_eq X χ h e))

end Family

end Langlands.Ngo.Hitchin
