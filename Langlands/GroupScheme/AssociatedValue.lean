import Langlands.GroupScheme.AffineAssociated
import Langlands.GroupScheme.TorsorSectionBaseChange

/-! # Evaluation and sections of the associated bundle after a base change -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor.Associated

open TwistBaseChange

variable {S T U : Scheme.{u}}

section Evaluation

variable {H : GroupScheme T} {P : FppfTorsor H} {R Z : Over T} [ModObj H.X R]
  (e : (sections P R).RepresentableBy Z) {W W' : Over T}

/-- Evaluation of the represented family at a point of the torsor. -/
def eval (p : W ⟶ P.X) : (W ⟶ Z) ≃ (W ⟶ R) :=
  e.homEquiv.trans (pairEquiv p).symm

theorem eval_comp (p : W ⟶ P.X) (z : W ⟶ Z) (i : W' ⟶ W) :
    eval e (i ≫ p) (i ≫ z) = i ≫ eval e p z := by
  let x : Family P R W := e.homEquiv z
  change (show Family P R W' from e.homEquiv (i ≫ z)).val (𝟙 _) (i ≫ p) =
    i ≫ x.val (𝟙 _) p
  rw [e.homEquiv_comp, x.naturality, Category.comp_id]
  change x.val (𝟙 _ ≫ i) (i ≫ p) = _
  rw [Category.id_comp]

theorem eval_smul (p : W ⟶ P.X) (z : W ⟶ Z) (g : W ⟶ H.X) :
    eval e (g • p) z = g • eval e p z :=
  (show Family P R W from e.homEquiv z).equivariant _ _ _

end Evaluation

variable {G : GroupScheme S} {a : T ⟶ S} {V : Over S} [ModObj G.X V]
  {P : FppfTorsor ((baseChange a).obj G)} {Z : Over T}

local instance pulledAction {Y : Over S} [ModObj G.X Y] :
    ModObj ((baseChange a).obj G).X ((Over.pullback a).obj Y) :=
  TwistBaseChange.action a G Y

variable (e : (sections P ((Over.pullback a).obj V)).RepresentableBy Z)
  (b : U ⟶ T) (c : U ⟶ S) (h : b ≫ a = c) {W W' : Over U}

/-- The pulled-back torsor with structure group identified over `c`. -/
abbrev changed (P : FppfTorsor ((baseChange a).obj G)) (b : U ⟶ T) (c : U ⟶ S)
    (h : b ≫ a = c) :=
  (P.pullback b).changeGroup (Descent.pullbackComparison a b c h G)

private def align (W : Over U) : (Over.map c).obj W ≅ (Over.map a).obj ((Over.map b).obj W) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 W.left ≫ (W.hom ≫ b) ≫ a = W.hom ≫ c
    rw [Category.id_comp, Category.assoc, h])

/-- Evaluate a point of the associated scheme at a point of the changed
torsor, with the value viewed over the original base. -/
def value (p : W ⟶ (changed P b c h).X) :
    ((Over.map b).obj W ⟶ Z) ≃ ((Over.map c).obj W ⟶ V) :=
  ((eval e (point b P.X W p)).trans (point a V _)).trans
    (Iso.homCongr (align b c h W).symm (Iso.refl V))

theorem value_left (p : W ⟶ (changed P b c h).X) (z : (Over.map b).obj W ⟶ Z) :
    (value e b c h p z).left =
      (eval e (point b P.X W p) z).left ≫ pullback.fst V.hom a := by
  change 𝟙 _ ≫ ((_ ≫ _) ≫ 𝟙 _) = _
  rw [Category.id_comp, Category.comp_id]
  rfl

theorem value_comp (p : W ⟶ (changed P b c h).X) (z : (Over.map b).obj W ⟶ Z)
    (i : W' ⟶ W) :
    value e b c h (i ≫ p) ((Over.map b).map i ≫ z) = (Over.map c).map i ≫ value e b c h p z := by
  apply Over.OverMorphism.ext
  have hp : point b P.X W' (i ≫ p) = (Over.map b).map i ≫ point b P.X W p :=
    (Over.mapPullbackAdj b).homEquiv_naturality_left_symm _ _
  rw [value_left, Over.comp_left, value_left]
  erw [hp]
  rw [eval_comp, Over.comp_left, Category.assoc]
  rfl

private theorem group_point (g : W ⟶ ((baseChange c).obj G).X) :
    (align b c h W).hom ≫ point a G.X _ (point b _ W
      (g ≫ (Descent.pullbackComparison a b c h G).inv.hom.hom)) = point c G.X W g := by
  apply Over.OverMorphism.ext
  change 𝟙 W.left ≫ ((g.left ≫ (Descent.pullbackComparison a b c h G).inv.hom.hom.left) ≫
    pullback.fst _ b) ≫ pullback.fst _ a = g.left ≫ pullback.fst _ c
  refine (Category.id_comp _).trans ((Category.assoc _ _ _).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (fun z => g.left ≫ z) (Descent.pullbackComparison_inv_fst a b c h G)

theorem value_smul (p : W ⟶ (changed P b c h).X) (z : (Over.map b).obj W ⟶ Z)
    (g : W ⟶ ((baseChange c).obj G).X) :
    value e b c h (g • p) z = point c G.X W g • value e b c h p z := by
  have formula (r : W ⟶ (changed P b c h).X) : value e b c h r z =
      (align b c h W).hom ≫ point a V _ (eval e (point b P.X W r) z) := by
    change _ ≫ _ ≫ 𝟙 V = _
    rw [Category.comp_id]
    rfl
  have hp : point b P.X W (g • p) =
      point b _ W (g ≫ (Descent.pullbackComparison a b c h G).inv.hom.hom) • point b P.X W p := by
    rw [changeGroup_smul]
    exact point_smul b ((baseChange a).obj G) P.X _ _
  rw [formula, formula, hp, eval_smul, point_smul a G V, ModObj.comp_smul]
  erw [group_point b c h g]

/-- A point of the associated scheme gives an equivariant section after
the specified base change, with the indicated value at every frame. -/
theorem exists_section (z : Over.mk b ⟶ Z) :
    ∃ s : (changed P b c h).SectionMap V, ∀ {W : Over U} (p : W ⟶ (changed P b c h).X),
      SectionMap.value s p = value e b c h p (Over.homMk (V := Over.mk b) W.hom rfl ≫ z) := by
  let Q := changed P b c h
  let t (W : Over U) : (Over.map b).obj W ⟶ Over.mk b := Over.homMk W.hom rfl
  let m := (point c V Q.X).symm (value e b c h (𝟙 Q.X) (t Q.X ≫ z))
  have hm {W : Over U} (p : W ⟶ Q.X) :
      point c V W (p ≫ m) = value e b c h p (t W ≫ z) := by
    have ht : (Over.map b).map p ≫ t Q.X = t W := Over.OverMorphism.ext (Over.w p)
    unfold m
    rw [(Over.mapPullbackAdj c).homEquiv_naturality_left_symm, Equiv.apply_symm_apply,
      ← value_comp, Category.comp_id, ← Category.assoc, ht]
  refine ⟨⟨m, ?_⟩, fun {_} p => hm p⟩
  intro W g p
  apply (point c V W).injective
  rw [hm, value_smul, point_smul c G V, hm]

/-- Conversely, the class of the pair consisting of a torsor point and
its section value descends along the torsor. -/
theorem exists_point (s : (changed P b c h).SectionMap V) :
    ∃ z : Over.mk b ⟶ Z, ∀ {W : Over U} (p : W ⟶ (changed P b c h).X),
      value e b c h p (Over.homMk (V := Over.mk b) W.hom rfl ≫ z) = SectionMap.value s p := by
  let Q := changed P b c h
  let m := (point b Z Q.X).symm ((value e b c h (𝟙 Q.X)).symm (SectionMap.value s (𝟙 Q.X)))
  have hm {W : Over U} (p : W ⟶ Q.X) :
      value e b c h p (point b Z W (p ≫ m)) = SectionMap.value s p := by
    have h₀ := value_comp e b c h (𝟙 Q.X) (point b Z Q.X m) p
    rw [Category.comp_id] at h₀
    rw [(Over.mapPullbackAdj b).homEquiv_naturality_left_symm, h₀]
    unfold m
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← SectionMap.value_comp, Category.comp_id]
  let π : Q.X ⟶ Over.mk (𝟙 U) := Over.homMk Q.X.hom
  have : EffectiveEpi π.left := by
    change EffectiveEpi Q.X.hom
    infer_instance
  obtain ⟨w, hw⟩ := CocycleTorsor.exists_desc π m (by
    intro W p p' _
    obtain ⟨g, rfl, _⟩ := Q.simplyTransitive p p'
    apply (point b Z W).injective
    apply (value e b c h (g • p)).injective
    rw [hm, value_smul, hm, SectionMap.value_smul])
  let z : Over.mk b ⟶ Z := Over.homMk (point b Z _ w).left (by
    rw [Over.w]
    exact Category.id_comp b)
  refine ⟨z, ?_⟩
  intro W p
  refine Eq.trans ?_ (hm p)
  apply congrArg (value e b c h p)
  rw [← hw, ← Category.assoc, (Over.mapPullbackAdj b).homEquiv_naturality_left_symm]
  apply Over.OverMorphism.ext
  change W.hom ≫ (point b Z _ w).left = (p.left ≫ Q.X.hom) ≫ (point b Z _ w).left
  rw [Over.w]

end Langlands.GroupScheme.FppfTorsor.Associated
