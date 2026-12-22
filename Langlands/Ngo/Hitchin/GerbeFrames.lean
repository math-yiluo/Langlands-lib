import Langlands.Ngo.Hitchin.RegularFrameAction
import Langlands.Ngo.LineGerbe
import Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart

/-! # Relative frames from the gerbe of regular fields -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor TwistBaseChange
open Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart
open Langlands.GroupScheme.SchemeAction.InvariantPullback
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

namespace DiscProduct

/-- Local conjugacy of points of a scheme of field values on smooth neighbourhoods. -/
def FieldConjugacy {S : Scheme.{u}} (G : GroupScheme S) (Z : Over S) [ModObj G.X Z] : Prop :=
  ∀ {T : Over S} (x y : T ⟶ Z) (t : T.left), ∃ (W : Over S) (i : W ⟶ T),
    Smooth i.left ∧ t ∈ Set.range i.left ∧ ∃ g : W ⟶ G.X, g • (i ≫ x) = i ≫ y

/-- Trivialize both torsors, locally conjugate their fields, and take the
coproduct of the resulting neighbourhoods. -/
theorem FieldConjugacy.locallyRelated {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S}
    [ModObj G.X Z] (hc : FieldConjugacy G Z) (P Q : QuotientObject G Z) : LocallyRelated P Q := by
  let T := P.P.X ⊗ Q.P.X
  let p : T ⟶ P.P.X := fst _ _
  let q : T ⟶ Q.P.X := snd _ _
  have ht : Flat T.hom := by unfold T; rw [Over.tensorObj_hom]; infer_instance
  have hl : LocallyOfFinitePresentation T.hom := by unfold T; rw [Over.tensorObj_hom]; infer_instance
  have hs : Surjective T.hom := by unfold T; rw [Over.tensorObj_hom]; infer_instance
  choose W i sm hr g hg using hc (p ≫ P.a.hom) (q ≫ Q.a.hom)
  have hf (t : T.left) : Flat (W t).hom := by rw [← Over.w (i t)]; infer_instance
  have hp (t : T.left) : LocallyOfFinitePresentation (W t).hom := by rw [← Over.w (i t)]; infer_instance
  have hv : Surjective (sigmaOver W).hom := by
    constructor
    intro s
    obtain ⟨t, rfl⟩ := hs.surj s
    obtain ⟨w, hw⟩ := hr t
    exact ⟨(sigmaOverι W t).left w, by
      rw [← Scheme.Hom.comp_apply, Over.w, ← Over.w (i t), Scheme.Hom.comp_apply, hw]⟩
  let f := fun t => g t • (i t ≫ p)
  let l := fun t => i t ≫ q
  refine ⟨sigmaOver W, IsZariskiLocalAtSource.sigmaDesc (P := @Flat) hf,
    IsZariskiLocalAtSource.sigmaDesc (P := @LocallyOfFinitePresentation) hp, hv,
    sigmaOverDesc W f, sigmaOverDesc W l, ?_⟩
  apply Over.OverMorphism.ext
  apply Sigma.hom_ext
  intro t
  have e : sigmaOverι W t ≫ sigmaOverDesc W f ≫ P.a.hom =
      sigmaOverι W t ≫ sigmaOverDesc W l ≫ Q.a.hom := by
    rw [ι_desc_assoc, ι_desc_assoc]
    unfold f l
    rw [P.a.equivariant, Category.assoc, Category.assoc, hg]
  exact congrArg Over.Hom.left e

end DiscProduct

namespace HiggsFiber
open DiscProduct
open scoped HiggsPair
attribute [local instance] TwistBaseChange.action

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {E : StabilizerEvaluation (G := G) b χ J.toGrp} {D : Scheme.{u}} {i : D ⟶ (family X S).left}
  {T W : Over D} {U : V.left.Opens} {rs : C.left.Opens}

local notation "G₀" => familyGroup X G S
local notation "Z₀" => fieldSpace a χ h
local notation "F₀" => Over.map (Over.hom (family X S))

variable (h) in
/-- The underlying field on a test of the restricted prescribed fibre. -/
def originalField (x : T ⟶ (Over.pullback i).obj Z₀) :
    (F₀).obj ((Over.map i).obj T) ⟶ V :=
  project χ a (point i Z₀ T x)

lemma originalField_char (x : T ⟶ (Over.pullback i).obj Z₀) :
    originalField h x ≫ χ = parameterAt a ((Over.map i).obj T) := by
  let z := point i Z₀ T x
  apply Over.OverMorphism.ext
  change (z.left ≫ pullback.fst χ.left a.left) ≫ χ.left = ((Over.map i).obj T).hom ≫ a.left
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    show z.left ≫ pullback.snd χ.left a.left = _ from Over.w z]

lemma originalField_comp (j : W ⟶ T) (x : T ⟶ (Over.pullback i).obj Z₀) :
    originalField h (j ≫ x) = (F₀).map ((Over.map i).map j) ≫ originalField h x := by
  unfold originalField project
  rw [(Over.mapPullbackAdj i).homEquiv_naturality_left_symm j, Functor.map_comp, Category.assoc]

lemma originalField_smul (g : T ⟶ ((baseChange i).obj G₀).X) (x : T ⟶ (Over.pullback i).obj Z₀) :
    originalField h (g • x) = SchemeAction.act (H := G) b
      (baseChangePointsEquiv (family X S).hom G _ (point i (G₀).X T g)) (originalField h x) := by
  unfold originalField
  rw [point_smul i G₀ Z₀]
  exact SchemeAction.invariantPullback_act (W := G) b χ a (fun _ g x => h.on_points χ g x) _ _

variable (he : E.IsGerbePresentation U) (hu : χ.left ⁻¹ᵁ rs ≤ U) (hi : Set.range (i ≫ a.left) ⊆ rs)

variable (h)

include he hu hi in
/-- The smooth local arrows of the regular gerbe conjugate arbitrary points
of the prescribed field space after restriction. -/
theorem fieldConjugacy_of_gerbe :
    FieldConjugacy ((baseChange i).obj G₀) ((Over.pullback i).obj Z₀) := by
  intro T x y t
  have hr (z : T ⟶ (Over.pullback i).obj Z₀) : Set.range (originalField h z).left ⊆ U := by
    rintro _ ⟨w, rfl⟩
    apply hu
    change χ.left ((originalField h z).left w) ∈ rs
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, originalField_char]
    exact hi ⟨T.hom w, rfl⟩
  obtain ⟨W, j, hj, ht, g, hg⟩ := he.local_arrow _ _ (hr x) (hr y)
    ((originalField_char x).trans (originalField_char y).symm) t
  let W' := Over.mk (j.left ≫ T.hom)
  let j' : W' ⟶ T := Over.homMk j.left rfl
  let k := (F₀).map ((Over.map i).map j')
  let g' : (F₀).obj ((Over.map i).obj W') ⟶ G.X := Over.homMk g.left (by
    rw [Over.w g, ← Over.w j]
    change j.left ≫ (T.hom ≫ i) ≫ (family X S).hom = ((j.left ≫ T.hom) ≫ i) ≫ (family X S).hom
    simp only [Category.assoc])
  let e : (W' ⟶ ((baseChange i).obj G₀).X) ≃ ((F₀).obj ((Over.map i).obj W') ⟶ G.X) :=
    (point i (G₀).X W').trans (baseChangePointsEquiv (family X S).hom G _).toEquiv
  refine ⟨W', j', hj, ht, e.symm g', ?_⟩
  apply (point i Z₀ W').injective
  apply project_injective χ a
  change originalField h (e.symm g' • (j' ≫ x)) = originalField h (j' ≫ y)
  rw [originalField_smul, originalField_comp, originalField_comp]
  change SchemeAction.act (H := G) b (e (e.symm g')) (k ≫ originalField h x) = k ≫ originalField h y
  rw [e.apply_symm_apply]
  let l : (F₀).obj ((Over.map i).obj W') ⟶ W := Over.homMk (𝟙 _) (by
    rw [Category.id_comp, ← Over.w j]
    change j.left ≫ (T.hom ≫ i) ≫ (family X S).hom = ((j.left ≫ T.hom) ≫ i) ≫ (family X S).hom
    simp only [Category.assoc])
  have hl : l ≫ j = k := Over.OverMorphism.ext (Category.id_comp _)
  have hl' : l ≫ g = g' := Over.OverMorphism.ext (Category.id_comp _)
  have hh := congrArg (l ≫ ·) hg
  rw [SchemeAction.naturality, hl', ← Category.assoc, hl, ← Category.assoc, hl] at hh
  exact hh

variable {h}

/-- Classification of the restricted fibre by centralizer torsors, relative
to the restriction of any reference pair in the global fibre. -/
def gerbeFrameEquivalence [IsAffineHom G.X.hom] (P : HiggsFiber X a χ h) :
    QuotientObject ((baseChange i).obj G₀) ((Over.pullback i).obj Z₀) ≌
      FppfTorsor ((baseChange i).obj (centralizer X J a).toGrp) := by
  have ha : IsAffineHom J.X.hom := he.affine
  have hs : Smooth J.X.hom := he.smooth
  let H := (baseChange i).obj (centralizer X J a).toGrp
  have : IsAffineHom ((baseChange i).obj G₀).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ i
      (MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X S).hom inferInstance)
  have : IsAffineHom H.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ i
      (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left ha)
  have : Smooth H.X.hom :=
    inferInstanceAs (Smooth (pullback.snd (pullback.snd J.X.hom a.left) i))
  exact (P.regularFrameAction he.band hu hi).frameEquivalence
    (FieldConjugacy.locallyRelated (fieldConjugacy_of_gerbe h he hu hi) _)

end HiggsFiber
end Langlands.Ngo.Hitchin
