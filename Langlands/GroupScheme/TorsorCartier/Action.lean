import Langlands.GroupScheme.TorsorCartier.Points
import Langlands.GroupScheme.TorsorCartier.Maps
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # The action and its shear on the patched scheme -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor.Cartier

attribute [local instance] affine_tensor flat_tensor

variable {S : Scheme.{u}} {G : GroupScheme S} {U D K T X : Over S}
    {P : Fiber G U} {i : K ⟶ U} {j : K ⟶ D} {A : Patch G i j}

namespace Chart
variable (C : Chart X P)

def operation : LocalMap U (G.X ⊗ X) X where
  eval a z := C.act a (z ≫ fst _ _) (z ≫ snd _ _)
  natural a t z := by rw [C.act_pre, Category.assoc, Category.assoc]

/-- The given map is the action in the specified coordinates. -/
def Acts (m : G.X ⊗ X ⟶ X) : Prop := ∀ {T : Over S} (a : T ⟶ U) (g : T ⟶ G.X) (x : T ⟶ X),
    lift g x ≫ m = C.act a g x

lemma acts {m : G.X ⊗ X ⟶ X} (h : C.operation.Realizes m) : C.Acts m := by
  intro T a g x
  rw [h a]
  change C.act a (lift g x ≫ fst _ _) (lift g x ≫ snd _ _) = _
  rw [lift_fst, lift_snd]

lemma shear [ModObj G.X X] (h : C.Acts γ[G.X, X]) :
    AffineArrows.InvertibleOn U (ModObj.leftSMul G.X X) := by
  intro T a z
  have he (g : T ⟶ G.X) (x : T ⟶ X) :
      lift g x ≫ ModObj.leftSMul G.X X = lift (C.act a g x) x := by
    rw [ModObj.lift_leftSMul, CategoryTheory.Hom.smul_def, h a]
  obtain ⟨g, hg, hu⟩ := C.simple a (z ≫ snd X X) (z ≫ fst X X)
  refine ⟨lift g (z ≫ snd X X), ?_, ?_⟩
  · dsimp only
    rw [he, hg, ← comp_lift, lift_fst_snd, Category.comp_id]
  · intro y hy
    have eq : lift (y ≫ fst G.X X) (y ≫ snd G.X X) = y := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [← eq, he] at hy
    have h₁ := congrArg (· ≫ fst X X) hy
    have h₂ := congrArg (· ≫ snd X X) hy
    rw [lift_fst] at h₁
    rw [lift_snd] at h₂
    rw [h₂] at h₁
    exact eq.symm.trans (congrArg₂ lift (hu _ h₁) h₂)

end Chart

namespace Model
variable (M : Model X A)

/-- An action which induces the specified actions in both charts. -/
structure Action (M : Model X A) where
  [action : ModObj G.X X]
  first : M.first.Acts γ[G.X, X]
  second : M.second.Acts γ[G.X, X]

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [IsAffineHom X.hom] [Flat X.hom]

lemma action_nonempty (h : AffineArrows i j) : Nonempty M.Action := by
  obtain ⟨m, ⟨hu, hd⟩, _⟩ := M.first.operation.glue h M.second.operation
    (fun a z => M.act_eq a (z ≫ fst _ _) (z ≫ snd _ _))
  have lu : M.first.Acts m := M.first.acts hu
  have ld : M.second.Acts m := M.second.acts hd
  have one : lift (1 : X ⟶ G.X) (𝟙 X) ≫ m = 𝟙 X := by
    apply h.ext
    · intro V a x
      rw [← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id, lu a, Chart.act_one]
    · intro V a x
      rw [← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id, ld a, Chart.act_one]
  let g := fst G.X (G.X ⊗ X)
  let k := snd G.X (G.X ⊗ X) ≫ fst G.X X
  let x := snd G.X (G.X ⊗ X) ≫ snd G.X X
  have mul : lift (g * k) x ≫ m = lift g (lift k x ≫ m) ≫ m := by
    apply h.ext
    · intro V a t
      rw [← Category.assoc, comp_lift, MonObj.comp_mul, lu a, Chart.act_mul,
        ← Category.assoc t _ m, comp_lift, ← Category.assoc t _ m, comp_lift, lu a, lu a]
    · intro V a t
      rw [← Category.assoc, comp_lift, MonObj.comp_mul, ld a, Chart.act_mul,
        ← Category.assoc t _ m, comp_lift, ← Category.assoc t _ m, comp_lift, ld a, ld a]
  have h1 {V : Over S} (z : V ⟶ X) : lift (1 : V ⟶ G.X) z ≫ m = z := by
    have w := congrArg (z ≫ ·) one
    rw [← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id] at w
    exact w
  have h2 {V : Over S} (p q : V ⟶ G.X) (z : V ⟶ X) :
      lift (p * q) z ≫ m = lift p (lift q z ≫ m) ≫ m := by
    let t := lift p (lift q z)
    have w := congrArg (t ≫ ·) mul
    rw [← Category.assoc, comp_lift, MonObj.comp_mul, ← Category.assoc t _ m, comp_lift,
      ← Category.assoc t _ m, comp_lift] at w
    simpa only [t, g, k, x, lift_fst, lift_snd_assoc, lift_snd] using w
  exact ⟨{ action := schemeActionOfPointLaws (H := G) m h1 h2, first := lu, second := ld }⟩

lemma Action.shear (L : M.Action) (h : AffineArrows i j) :
    letI := L.action
    IsIso (ModObj.leftSMul G.X X) := by
  let := L.action
  exact h.isIso (M.first.shear L.first) (M.second.shear L.second)

end Model

lemma lfp_of_shear [IsAffineHom X.hom] [Flat X.hom] [Surjective X.hom]
    [LocallyOfFinitePresentation G.X.hom] [ModObj G.X X] (h : IsIso (ModObj.leftSMul G.X X)) :
    LocallyOfFinitePresentation X.hom := by
  have e : (ModObj.leftSMul G.X X).left ≫ Limits.pullback.snd X.hom X.hom =
      Limits.pullback.snd G.X.hom X.hom :=
    congrArg CommaMorphism.left (ModObj.leftSMul_snd (M := G.X) (X := X))
  have : IsIso (ModObj.leftSMul G.X X).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (ModObj.leftSMul G.X X)))
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @LocallyOfFinitePresentation)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := X.hom) (g := X.hom)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  rw [← IsIso.inv_hom_id_assoc (ModObj.leftSMul G.X X).left (Limits.pullback.snd X.hom X.hom), e]
  infer_instance

lemma Chart.range (C : Chart X P) (u : U.left) : U.hom u ∈ Set.range X.hom := by
  obtain ⟨x, rfl⟩ := P.surjective.surj u
  exact ⟨C.p x, congrArg (fun f : P.X.left ⟶ S => f x) C.square.w⟩

lemma Model.surjective (M : Model X A) {I : S.IdealSheafData} (c : IsCartierPatch I i j) :
    Surjective X.hom := by
  constructor
  intro s
  by_cases hs : s ∈ I.support
  · change s ∈ (I.support : Set S) at hs
    rw [← I.range_subschemeι] at hs
    obtain ⟨z, rfl⟩ := hs
    have := c.over_divisor
    obtain ⟨d, rfl⟩ := (inferInstance : Surjective (Limits.pullback.snd D.hom I.subschemeι)).surj z
    have w : D.hom (Limits.pullback.fst D.hom I.subschemeι d) =
        I.subschemeι (Limits.pullback.snd D.hom I.subschemeι d) :=
      congrArg (fun f : Limits.pullback D.hom I.subschemeι ⟶ S => f d) Limits.pullback.condition
    rw [← w]
    exact M.second.range _
  · have := c.openImmersion
    have hs' : s ∈ U.hom.opensRange := by rw [c.complement]; exact hs
    obtain ⟨u, rfl⟩ := (show s ∈ Set.range U.hom from hs')
    exact M.first.range _

lemma model_nonempty [IsAffineHom G.X.hom] (h : AffineObjects i j) (A : Patch G i j) :
    ∃ X : Over S, IsAffineHom X.hom ∧ Flat X.hom ∧ Nonempty (Model X A) := by
  have ha (V : Over S) : IsAffineHom ((baseChange V.hom).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom G.X.hom›
  have := ha U
  have := ha D
  have hb : IsPullback (A.e.iso.hom.left ≫ projection G j A.Q) ((reindex G i).obj A.P).X.hom
      A.Q.X.hom j.left := by
    apply IsPullback.of_iso_pullback _ ((Over.forget K.left).mapIso A.e.iso) rfl
      (Over.w A.e.iso.hom)
    constructor
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ j.left) (Over.w A.e.iso.hom)
  obtain ⟨X, p, q, ha, hf, hp, hq, hw⟩ := h A.P.X A.Q.X ((reindex G i).obj A.P).X
    (projection G i A.P) _ A.P.affine A.P.flat A.Q.affine A.Q.flat
    (IsPullback.of_hasPullback A.P.X.hom i.left) hb
  rw [Category.assoc] at hw
  exact ⟨X, ha, hf, ⟨⟨⟨p, hp⟩, ⟨q, hq⟩, hw.symm⟩⟩⟩

end Langlands.GroupScheme.FppfTorsor.Cartier
