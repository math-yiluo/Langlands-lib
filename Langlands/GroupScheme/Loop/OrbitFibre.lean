import Langlands.GroupScheme.TorsorTwistDescent
import Langlands.GroupScheme.TorsorExtension

/-! # Fibres of an orbit projection of a torsor -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H G : GroupScheme S} {P : FppfTorsor G} {Z : Over S}

/-- An fppf projection whose fibres on all tests are precisely the subgroup orbits. -/
structure OrbitProjection (i : H ⟶ G) (P : FppfTorsor G) (q : P.X ⟶ Z) : Prop where
  flat : Flat q.left
  lfp : LocallyOfFinitePresentation q.left
  surjective : Surjective q.left
  fibres : ∀ (T : Over S) (x y : T ⟶ P.X), x ≫ q = y ≫ q ↔
    ∃ h : T ⟶ H.X, (h ≫ i.hom.hom) • x = y

namespace OrbitProjection

variable {i : H ⟶ G} {q : P.X ⟶ Z} (hq : OrbitProjection i P q)

include hq

theorem invariant {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.X) :
    ((h ≫ i.hom.hom) • p) ≫ q = p ≫ q :=
  ((hq.fibres _ _ _).mpr ⟨h, rfl⟩).symm

/-- Any reduction of structure group gives a section of the orbit space. -/
theorem section_of_along {R : FppfTorsor H} (a : Along i R P) :
    ∃ s : 𝟙_ (Over S) ⟶ Z, toUnit R.X ≫ s = a.hom ≫ q := by
  have : EffectiveEpi (toUnit R.X).left := inferInstanceAs (EffectiveEpi R.X.hom)
  refine CocycleTorsor.exists_desc _ _ ?_
  intro T x y _
  obtain ⟨h, rfl, -⟩ := R.simplyTransitive x y
  rw [← Category.assoc, ← Category.assoc, a.equivariant, hq.invariant]

omit hq in
private abbrev fibre (q : P.X ⟶ Z) (s : 𝟙_ (Over S) ⟶ Z) : Over S :=
  Over.mk (pullback.snd q.left s.left)

omit hq in
private def inclusion (q : P.X ⟶ Z) (s : 𝟙_ (Over S) ⟶ Z) : fibre (P := P) q s ⟶ P.X :=
  Over.homMk (pullback.fst q.left s.left) (by
    rw [← Over.w q, ← Category.assoc, pullback.condition, Category.assoc, Over.w s]
    exact Category.comp_id _)

omit hq in
private lemma inclusion_mono (q : P.X ⟶ Z) (s : 𝟙_ (Over S) ⟶ Z) :
    Mono (inclusion (P := P) q s) where
  right_cancellation {T} x y h := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun f => f.left) h
    · exact (Over.w x).trans (Over.w y).symm

omit hq in
private lemma fibre_iff (q : P.X ⟶ Z) (s : 𝟙_ (Over S) ⟶ Z) {T : Over S} (p : T ⟶ P.X) :
    p ≫ q = toUnit T ≫ s ↔ ∃ x : T ⟶ fibre (P := P) q s, x ≫ inclusion (P := P) q s = p := by
  constructor
  · intro e
    have h : p.left ≫ q.left = T.hom ≫ s.left := congrArg (fun f => f.left) e
    exact ⟨Over.homMk (pullback.lift p.left T.hom h) (pullback.lift_snd _ _ _),
      Over.OverMorphism.ext (pullback.lift_fst _ _ _)⟩
  · rintro ⟨x, rfl⟩
    apply Over.OverMorphism.ext
    change (x.left ≫ pullback.fst q.left s.left) ≫ q.left = T.hom ≫ s.left
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ s.left) (Over.w x)

set_option maxHeartbeats 900000 in
/-- The fibre over a section is a torsor under the subgroup, with its equivariant inclusion. -/
theorem reduction [Mono i.hom.hom] (s : 𝟙_ (Over S) ⟶ Z) :
    ∃ (R : FppfTorsor H) (a : Along i R P), Mono a.hom ∧
      ∀ (T : Over S) (p : T ⟶ P.X), p ≫ q = toUnit T ≫ s ↔ ∃ x : T ⟶ R.X, x ≫ a.hom = p := by
  let Y := fibre (P := P) q s
  let j : Y ⟶ P.X := inclusion (P := P) q s
  have : Mono j := inclusion_mono (P := P) q s
  have hj : j ≫ q = toUnit Y ≫ s := (fibre_iff (P := P) q s j).mpr ⟨𝟙 _, Category.id_comp _⟩
  let p := (fst H.X Y ≫ i.hom.hom) • (snd H.X Y ≫ j)
  have hp : p ≫ q = toUnit _ ≫ s := by
    unfold p
    rw [hq.invariant, Category.assoc, hj, comp_toUnit_assoc]
  obtain ⟨a, ha⟩ := (fibre_iff (P := P) q s p).mp hp
  have act {T : Over S} (h : T ⟶ H.X) (x : T ⟶ Y) :
      (lift h x ≫ a) ≫ j = (h ≫ i.hom.hom) • (x ≫ j) := by
    change (lift h x ≫ a) ≫ inclusion (P := P) q s = _
    rw [Category.assoc, ha]
    unfold p
    rw [ModObj.comp_smul, lift_fst_assoc, lift_snd_assoc]
  let : ModObj H.X Y := schemeActionOfPointLaws (H := H) a (by
    intro T x
    apply (cancel_mono j).mp
    rw [act, MonObj.one_comp, one_smul]) (by
    intro T h h' x
    apply (cancel_mono j).mp
    rw [act, act, act, MonObj.mul_comp, mul_smul])
  have heq {T : Over S} (h : T ⟶ H.X) (x : T ⟶ Y) :
      (h • x) ≫ j = (h ≫ i.hom.hom) • (x ≫ j) := act h x
  have : Flat q.left := hq.flat
  have : LocallyOfFinitePresentation q.left := hq.lfp
  have : Surjective q.left := hq.surjective
  have hiso : IsIso (ModObj.leftSMul H.X Y) := by
    rw [ModObj.isIso_leftSMul_iff]
    intro T x y
    obtain ⟨h, hh⟩ := (hq.fibres T (x ≫ j) (y ≫ j)).mp (by
      rw [Category.assoc, Category.assoc, hj, comp_toUnit_assoc, comp_toUnit_assoc])
    refine ⟨h, (cancel_mono j).mp ((heq h x).trans hh), fun g hg => ?_⟩
    apply (cancel_mono i.hom.hom).mp
    exact (P.simplyTransitive (x ≫ j) (y ≫ j)).unique (by rw [← heq, hg]) hh
  let R : FppfTorsor H := {
    X := Y
    flat := inferInstanceAs (Flat (pullback.snd q.left s.left))
    lfp := inferInstanceAs (LocallyOfFinitePresentation (pullback.snd q.left s.left))
    surjective := inferInstanceAs (Surjective (pullback.snd q.left s.left))
    isIso_leftSMul := hiso }
  exact ⟨R, ⟨j, heq⟩, ‹Mono j›, fun _ => fibre_iff (P := P) q s⟩

open TwistBaseChange

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back an orbit projection preserves the all-test fibre criterion. -/
theorem pull {T : Scheme.{u}} (b : T ⟶ S) :
    OrbitProjection ((baseChange b).map i) (P.pullback b) ((Over.pullback b).map q) where
  flat := MorphismProperty.overPullbackMap (P := @Flat) b q hq.flat
  lfp := MorphismProperty.overPullbackMap (P := @LocallyOfFinitePresentation) b q hq.lfp
  surjective := MorphismProperty.overPullbackMap (P := @Surjective) b q hq.surjective
  fibres W x y := by
    rw [← (point b Z W).injective.eq_iff, point_map, point_map, hq.fibres]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨(point b H.X W).symm h, (point b P.X W).injective ?_⟩
      erw [point_smul b G P.X, point_map b i.hom.hom, Equiv.apply_symm_apply, hh]
    · rintro ⟨h, hh⟩
      refine ⟨point b H.X W h, ?_⟩
      have e := congrArg (point b P.X W) hh
      erw [point_smul b G P.X, point_map b i.hom.hom] at e
      exact e

/-- Transport the orbit description along compatible group isomorphisms. -/
theorem change {H' G' : GroupScheme S} (a : H ≅ H') (b : G ≅ G') (i' : H' ⟶ G')
    (e : i ≫ b.hom = a.hom ≫ i') : OrbitProjection i' (P.changeGroup b) q where
  flat := hq.flat
  lfp := hq.lfp
  surjective := hq.surjective
  fibres W x y := by
    have he : a.hom.hom.hom ≫ i'.hom.hom ≫ b.inv.hom.hom = i.hom.hom := by
      have h : a.hom.hom.hom ≫ i'.hom.hom = i.hom.hom ≫ b.hom.hom.hom :=
        congrArg (fun u : H ⟶ G' => u.hom.hom) e.symm
      erw [← Category.assoc, h, Category.assoc, ((Grp.forget (Over S)).mapIso b).hom_inv_id,
        Category.comp_id]
    erw [hq.fibres]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h ≫ a.hom.hom.hom, ?_⟩
      erw [changeGroup_smul, Category.assoc, Category.assoc, he]
      exact hh
    · rintro ⟨h, hh⟩
      refine ⟨h ≫ a.inv.hom.hom, ?_⟩
      rw [changeGroup_smul, Category.assoc] at hh
      erw [← he, Category.assoc, ← Category.assoc a.inv.hom.hom,
        ((Grp.forget (Over S)).mapIso a).inv_hom_id, Category.id_comp]
      exact hh

/-- Two reductions giving the same section are isomorphic compatibly with marked points. -/
theorem compare [Mono i.hom.hom] {R R' : FppfTorsor H}
    (a : Along i R P) (b : Along i R' P) (s : 𝟙_ (Over S) ⟶ Z)
    (ha : toUnit R.X ≫ s = a.hom ≫ q) (hb : toUnit R'.X ≫ s = b.hom ≫ q)
    {W : Over S} (r : W ⟶ R.X) (r' : W ⟶ R'.X) (h : r ≫ a.hom = r' ≫ b.hom) :
    ∃ e : R ⟶ R', r ≫ e.iso.hom = r' := by
  obtain ⟨D, j, hj, hl⟩ := hq.reduction s
  have aux {U : FppfTorsor H} (c : Along i U P) (hc : toUnit U.X ≫ s = c.hom ≫ q) :
      ∃ e : U ⟶ D, e.iso.hom ≫ j.hom = c.hom := by
    obtain ⟨l, hl⟩ := (hl U.X c.hom).mp hc.symm
    have he {T : Over S} (g : T ⟶ H.X) (x : T ⟶ U.X) : (g • x) ≫ l = g • (x ≫ l) := by
      apply (cancel_mono j.hom).mp
      rw [Category.assoc, hl, c.equivariant, j.equivariant, Category.assoc, hl]
    let f : U.EquivariantMap D.X := ⟨l, he⟩
    exact ⟨f.toHom, hl⟩
  obtain ⟨e, he⟩ := aux a ha
  obtain ⟨e', he'⟩ := aux b hb
  refine ⟨e ≫ e'.symm, ?_⟩
  change r ≫ e.iso.hom ≫ e'.iso.inv = r'
  apply (cancel_mono e'.iso.hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono j.hom).mp
  rw [Category.assoc, Category.assoc, he, he', h]

end OrbitProjection
end Langlands.GroupScheme.FppfTorsor
