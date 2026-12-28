import Langlands.Ngo.Hitchin.KernelGluingThin

/-! # Canonical sections of a pair where its map is invertible -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.KernelGluing

attribute [local instance] TwistBaseChange.action

section Point
variable {S T : Scheme.{u}} (b : T ⟶ S) {Z : Over S} (z : 𝟙_ (Over S) ⟶ Z)

@[reassoc] lemma pullbackPoint_fst :
    (pullbackPoint b z).left ≫ pullback.fst Z.hom b = b ≫ z.left := by
  change ((TwistBaseChange.point b Z _) (pullbackPoint b z)).left = _
  rw [pullbackPoint, Equiv.apply_symm_apply]
  rfl

end Point

section Frame
variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  (z : 𝟙_ (Over S) ⟶ Z) [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  {X' : Over S} (F : QuotientObject.Fiber G Z X') {D : Scheme.{u}} (q : D ⟶ X'.left)

/-- A section of the torsor of a pair over `q` that the map of the pair sends to the
point `z`. -/
def IsCanonical (v : D ⟶ F.P.X.left) : Prop :=
  v ≫ F.P.X.hom = q ∧ v ≫ F.a.hom.left ≫ pullback.fst Z.hom X'.hom = q ≫ X'.hom ≫ z.left

variable (hq : IsIso ((Over.pullback (q ≫ X'.hom)).map (orbit (G := G) z)))

include hq in
/-- Where the orbit map of `z` is invertible, a canonical section exists. -/
theorem exists_canonical : ∃ v, IsCanonical z F q v := by
  let W : Over S := Over.mk (q ≫ X'.hom)
  let f : W ⟶ X' := Over.homMk q rfl
  let R := QuotientObject.restrict G Z f F
  have := fiber_isIso_a z W hq R
  let s : 𝟙_ (Over D) ⟶ R.P.X := pullbackPoint W.hom z ≫ inv R.a.hom
  have hs : s.left ≫ pullback.snd F.P.X.hom q = 𝟙 D := Over.w s
  refine ⟨s.left ≫ FppfTorsor.projection G f F.P, ?_, ?_⟩
  · change (s.left ≫ pullback.fst F.P.X.hom q) ≫ F.P.X.hom = q
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs]
    exact Category.id_comp q
  · rw [Category.assoc, ← QuotientObject.restrict_fst G Z f F]
    change (pullbackPoint W.hom z ≫ inv R.a.hom).left ≫ R.a.hom.left ≫ _ = _
    rw [← Category.assoc, ← Over.comp_left, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      pullbackPoint_fst]
    rfl

include hq in
/-- Where the orbit map of `z` is invertible, a canonical section is unique. -/
theorem canonical_unique {v v' : D ⟶ F.P.X.left} (hv : IsCanonical z F q v)
    (hv' : IsCanonical z F q v') : v = v' := by
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hv1', hv2'⟩ := hv'
  let W : Over S := Over.mk (q ≫ X'.hom)
  let f : W ⟶ X' := Over.homMk q rfl
  have := fiber_isIso_a z W hq (QuotientObject.restrict G Z f F)
  let lift' (w : D ⟶ F.P.X.left) (hw : w ≫ F.P.X.hom = q) :
      𝟙_ (Over D) ⟶ (QuotientObject.restrict G Z f F).P.X :=
    Over.homMk (pullback.lift w (𝟙 D) (by rw [hw]; exact (Category.id_comp _).symm))
      (pullback.lift_snd _ _ _)
  have key : lift' v hv1 ≫ (QuotientObject.restrict G Z f F).a.hom =
      lift' v' hv1' ≫ (QuotientObject.restrict G Z f F).a.hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc,
        QuotientObject.restrict_fst G Z f F]
      simp only [lift', Over.homMk_left, FppfTorsor.projection, pullback.lift_fst_assoc]
      rw [hv2, hv2']
    · exact (Over.w _).trans (Over.w _).symm
  have e := congrArg (fun w => w.left ≫ pullback.fst F.P.X.hom q) ((cancel_mono _).mp key)
  simp only [lift', Over.homMk_left] at e
  erw [pullback.lift_fst, pullback.lift_fst] at e
  exact e

end Frame

end Langlands.Ngo.Hitchin.KernelGluing
