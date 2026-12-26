import Langlands.Ngo.Hitchin.PicardModel.CongruenceAffine

/-! # Gluing congruence lifts on flat tests -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.CongruenceLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S Z D E : Scheme.{u}} {z : Z ⟶ S} {T J K : Over S} {i : J ⟶ K}

/-- Lifting on all flat tests over the base. -/
def Lifting (z : Z ⟶ S) (i : J ⟶ K) : Prop :=
  ∀ (T : Over S) [Flat T.hom] (y : T ⟶ K) (e : T ⟶ J),
    Agree z y (e ≫ i) → ∃! p : T ⟶ J, p ≫ i = y

theorem Lifting.inj (h : Lifting z i) [Flat T.hom] :
    Function.Injective fun p : T ⟶ J => p ≫ i := by
  intro p q hpq
  exact (h T (p ≫ i) p (fun _ _ _ _ => rfl)).unique rfl hpq.symm

theorem Agree.precomp {x y : T ⟶ K} (h : Agree z x y) {A : Over S} (a : A ⟶ T) :
    Agree z (a ≫ x) (a ≫ y) := by
  intro D g w hw
  rw [← Category.assoc, ← Category.assoc]
  exact h (g ≫ a) w hw

private theorem bare_iff {y : T ⟶ K} :
    (∃! p : T ⟶ J, p ≫ i = y) ↔ (∃! p : T.left ⟶ J.left, p ≫ i.left = y.left) := by
  constructor
  · rintro ⟨p, hp, hu⟩
    refine ⟨p.left, congrArg CommaMorphism.left hp, ?_⟩
    intro q hq
    have hw : q ≫ J.hom = T.hom := by rw [← i.w, ← Category.assoc, hq, y.w]
    exact congrArg CommaMorphism.left (hu (Over.homMk q hw) (Over.OverMorphism.ext hq))
  · rintro ⟨p, hp, hu⟩
    have hw : p ≫ J.hom = T.hom := by rw [← i.w, ← Category.assoc, hp, y.w]
    exact ⟨Over.homMk p hw, Over.OverMorphism.ext hp, fun q hq =>
      Over.OverMorphism.ext (hu q.left (congrArg CommaMorphism.left hq))⟩

private theorem glue {A B : Scheme.{u}} (𝒰 : D.OpenCover.{v}) (f : A ⟶ B) (x : D ⟶ B)
    (h : ∀ j, ∃! p : 𝒰.X j ⟶ A, p ≫ f = 𝒰.f j ≫ x)
    (he : ∀ j k (p q : pullback (𝒰.f j) (𝒰.f k) ⟶ A),
      p ≫ f = pullback.fst _ _ ≫ 𝒰.f j ≫ x → q ≫ f = pullback.fst _ _ ≫ 𝒰.f j ≫ x → p = q) :
    ∃! p : D ⟶ A, p ≫ f = x := by
  choose p hp hu using h
  have hc : ∀ j k, pullback.fst (𝒰.f j) (𝒰.f k) ≫ p j = pullback.snd _ _ ≫ p k := by
    intro j k
    apply he j k
    · rw [Category.assoc, hp]
    · rw [Category.assoc, hp, pullback.condition_assoc]
  refine ⟨𝒰.glueMorphisms p hc, ?_, ?_⟩
  · apply 𝒰.hom_ext
    intro j
    rw [← Category.assoc, 𝒰.ι_glueMorphisms, hp]
  · intro q hq
    apply 𝒰.hom_ext
    intro j
    rw [𝒰.ι_glueMorphisms]
    exact hu j _ (by dsimp only; rw [Category.assoc, hq])

private theorem bare_of_affine {A B : Scheme.{u}} (f : A ⟶ B) (x : D ⟶ B)
    (h : ∀ (E : Scheme.{u}) [IsAffine E] (g : E ⟶ D) [IsOpenImmersion g],
      ∃! p : E ⟶ A, p ≫ f = g ≫ x) : ∃! p : D ⟶ A, p ≫ f = x := by
  apply glue D.affineCover f x (fun j => h _ _)
  intro j k p q hp hq
  let 𝒱 := (pullback (D.affineCover.f j) (D.affineCover.f k)).affineCover
  apply 𝒱.hom_ext
  intro l
  apply (h _ (𝒱.f l ≫ pullback.fst _ _ ≫ D.affineCover.f j)).unique
  · rw [Category.assoc, hp, Category.assoc, Category.assoc]
  · rw [Category.assoc, hq, Category.assoc, Category.assoc]

/-- Affine tests suffice by uniqueness on affine charts of the overlaps. -/
theorem AffineLifting.all (h : AffineLifting z i) : Lifting z i := by
  intro T _ y e hy
  rw [bare_iff]
  apply bare_of_affine
  intro D _ g _
  let a : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g
  have hf : Flat (Over.mk (g ≫ T.hom)).hom := inferInstanceAs (Flat (g ≫ T.hom))
  have ha : IsAffine (Over.mk (g ≫ T.hom)).left := inferInstanceAs (IsAffine D)
  exact bare_iff.mp (h _ (a ≫ y) (a ≫ e) (by rw [Category.assoc]; exact hy.precomp a))

/-- It suffices to lift on flat tests factoring through a member of an open cover. -/
theorem of_cover (𝒰 : S.OpenCover.{v})
    (h : ∀ j (T : Over S) [Flat T.hom], (∃ a : T.left ⟶ 𝒰.X j, a ≫ 𝒰.f j = T.hom) →
      ∀ (y : T ⟶ K) (e : T ⟶ J), Agree z y (e ≫ i) → ∃! p : T ⟶ J, p ≫ i = y) :
    Lifting z i := by
  intro T _ y e hy
  let 𝒱 := 𝒰.pullback₁ T.hom
  have hl (j : 𝒰.I₀) {D : Scheme.{u}} (g : D ⟶ T.left) [IsOpenImmersion g]
      (b : D ⟶ 𝒰.X j) (hb : b ≫ 𝒰.f j = g ≫ T.hom) :
      ∃! p : D ⟶ J.left, p ≫ i.left = g ≫ y.left := by
    let a : Over.mk (g ≫ T.hom) ⟶ T := Over.homMk g
    have hf : Flat (Over.mk (g ≫ T.hom)).hom := inferInstanceAs (Flat (g ≫ T.hom))
    exact bare_iff.mp (h j _ ⟨b, hb⟩ (a ≫ y) (a ≫ e)
      (by rw [Category.assoc]; exact hy.precomp a))
  rw [bare_iff]
  apply glue 𝒱 _ _ (fun j => hl j (𝒱.f j) (𝒰.pullbackHom T.hom j) (𝒰.pullbackHom_map T.hom j))
  intro j k p q hp hq
  have h' := hl j (pullback.fst (𝒱.f j) (𝒱.f k) ≫ 𝒱.f j)
    (pullback.fst _ _ ≫ 𝒰.pullbackHom T.hom j) (by rw [Category.assoc, 𝒰.pullbackHom_map, Category.assoc])
  rw [Category.assoc] at h'
  exact h'.unique hp hq

end Langlands.Ngo.Hitchin.CongruenceLift
