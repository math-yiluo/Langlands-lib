import Langlands.Geometry.Perverse.AffineChartPush
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LineOver

/-! # Compact pushforward after a nontrivial Kummer twist -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X Y U V Z : Over (Spec (.of k))}
local notation "K₀" => Spec (CommRingCat.of k)
local notation "D₀" => ProjectiveLine.affineChart (K₀)
local notation "D₁" => ProjectiveLine.infinityChart (K₀)

private lemma lineOverlap (j : U ⟶ Y) (b : U.left ⟶ (fourierPuncturedLine k).left)
    {q : Y.left ⟶ affineLine k} (cj : IsPullback j.left b q (puncturedLineInclusion k))
    (i : Y ⟶ Z) (m : V ⟶ Z) {g : Z.left ⟶ ProjectiveLine (K₀)} {r : V.left ⟶ affineLine k}
    (cy : IsPullback q i.left D₀ g) (cv : IsPullback r m.left D₁ g) :
    ∃ n : U ⟶ V, IsPullback n j m i := by
  have d := cj.flip.paste_horiz (ProjectiveLine.isPullback_affineChart_infinityChart (K₀))
  rw [cy.w] at d
  obtain ⟨a, ha, ha'⟩ := cv.exists_lift _ (j.left ≫ i.left) (by rw [Category.assoc]; exact d.w)
  let n : U ⟶ V := Over.homMk a (by rw [← m.w, ← Category.assoc, ha', Category.assoc, i.w, j.w])
  refine ⟨n, IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext ha') ?_⟩
  change IsPullback a j.left m.left i.left
  apply IsPullback.of_right _ ha' cv
  rw [ha]
  exact d

private lemma chartsCover (i : Y ⟶ Z) (m : V ⟶ Z) {g : Z.left ⟶ ProjectiveLine (K₀)}
    {q : Y.left ⟶ affineLine k} {r : V.left ⟶ affineLine k}
    (cy : IsPullback q i.left D₀ g) (cv : IsPullback r m.left D₁ g) :
    Set.range i.left.base ∪ Set.range m.left.base = Set.univ := by
  rw [Scheme.range_snd_of_isPullback cy, Scheme.range_snd_of_isPullback cv]
  apply Set.eq_univ_of_forall
  intro x
  have h : g x ∈ (D₀).opensRange ⊔ (D₁).opensRange := by
    rw [ProjectiveLine.opensRange_affineChart_sup_opensRange_infinityChart]
    trivial
  exact (TopologicalSpace.Opens.mem_sup).mp h

set_option maxHeartbeats 1400000 in
private lemma lineCharts (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ K₀))
    (j : U ⟶ Y) (b : U.left ⟶ (fourierPuncturedLine k).left)
    (cj : IsPullback j.left b q (puncturedLineInclusion k)) :
    ∃ (Z V : Over (K₀)) (π : Z ⟶ X) (i : Y ⟶ Z) (m : V ⟶ Z) (n : U ⟶ V),
      IsProper π.left ∧ IsOpenImmersion i.left ∧ IsOpenImmersion m.left ∧
      IsAffineHom (m ≫ π).left ∧ LocallyOfFiniteType (m ≫ π).left ∧
      i ≫ π = p ∧ IsPullback n j m i ∧ Set.range i.left.base ∪ Set.range m.left.base = Set.univ := by
  let f := ProjectiveLine (K₀) ↘ K₀
  let Z := Over.mk (pullback.snd f X.hom ≫ X.hom)
  let g : Z.left ⟶ ProjectiveLine (K₀) := pullback.fst f X.hom
  let π : Z ⟶ X := Over.homMk (pullback.snd f X.hom) rfl
  have cz : IsPullback g π.left f X.hom := IsPullback.of_hasPullback _ _
  have hp : IsProper π.left := MorphismProperty.of_isPullback cz (inferInstanceAs (IsProper f))
  have w : (q ≫ D₀) ≫ f = p.left ≫ X.hom := by
    rw [Category.assoc, ProjectiveLine.affineChart_over, c.w]
  obtain ⟨a, ha, ha'⟩ := cz.exists_lift _ _ w
  let i : Y ⟶ Z := Over.homMk a (by rw [← π.w, ← Category.assoc, ha', p.w])
  have cy : IsPullback q i.left D₀ g := by
    change IsPullback q a D₀ g
    apply IsPullback.of_bot _ ha.symm cz
    rw [ha', ProjectiveLine.affineChart_over]
    exact c.flip
  let V := Over.mk (pullback.snd D₁ g ≫ Z.hom)
  let m : V ⟶ Z := Over.homMk (pullback.snd D₁ g) rfl
  let r : V.left ⟶ affineLine k := pullback.fst D₁ g
  have cv : IsPullback r m.left D₁ g := IsPullback.of_hasPullback _ _
  obtain ⟨n, hn⟩ := lineOverlap j b cj i m cy cv
  have ct : IsPullback r (m ≫ π).left (affineLine k ↘ K₀) X.hom := by
    have h := cv.paste_vert cz
    rw [ProjectiveLine.infinityChart_over] at h
    exact h
  exact ⟨Z, V, π, i, m, n, hp,
    MorphismProperty.of_isPullback cy (inferInstanceAs (IsOpenImmersion D₀)),
    MorphismProperty.of_isPullback cv (inferInstanceAs (IsOpenImmersion D₁)),
    MorphismProperty.of_isPullback ct (inferInstanceAs (IsAffineHom (affineLine k ↘ K₀))),
    MorphismProperty.of_isPullback ct (inferInstanceAs (LocallyOfFiniteType (affineLine k ↘ K₀))),
    Over.OverMorphism.ext ha', hn, chartsCover i m cy cv⟩

variable [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k).Prime]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]

set_option maxHeartbeats 1500000 in
/-- Compact pushforward of a nonpositive Kummer twist along the punctured line
is nonpositive in the middle t-structure if the untwisted complex is
dualizable near zero and the base is smooth. -/
lemma le_kummerShriek [Smooth X.hom] (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ K₀))
    (j : U ⟶ Y) (b : U.left ⟶ (fourierPuncturedLine k).left)
    (cj : IsPullback j.left b q (puncturedLineInclusion k))
    (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (χ : AddChar (ZMod n) (PadicAlgCl ℓ)) (hχ : χ ≠ 1)
    (A : Db ℓ Y.left) (W : Y.left.Opens) (hc : Set.range j.left.base ∪ (W : Set Y.left) = Set.univ)
    (hl : IsDualizable ((pull ℓ W.ι).obj A).obj)
    (ha : le ℓ U.left 0 ((pull ℓ j.left).obj A ⊗
      (pull ℓ b).obj (boundedConstructibleKummerLine k ℓ n hζ₀ χ))) :
    le ℓ X.left 0 ((boundedConstructibleLowerShriek ℓ (j ≫ p)).obj ((pull ℓ j.left).obj A ⊗
      (pull ℓ b).obj (boundedConstructibleKummerLine k ℓ n hζ₀ χ))) := by
  obtain ⟨Z, V, π, i, m, u, hp, hi, hm, hmπ, ht, hw, cu, hcov⟩ := lineCharts p q c j b cj
  have : LocallyOfFiniteType Z.hom := by rw [← π.w]; infer_instance
  have : QuasiCompact Z.hom := by rw [← π.w]; infer_instance
  have : IsSeparated Z.hom := by rw [← π.w]; infer_instance
  have : LocallyOfFiniteType V.hom := by rw [← m.w]; infer_instance
  have : QuasiCompact V.hom := by rw [← (m ≫ π).w]; infer_instance
  have : IsSeparated V.hom := by rw [← m.w]; infer_instance
  have : IsOpenImmersion u.left := MorphismProperty.of_isPullback
    (cu.flip.map (Over.forget _)) hi
  let Q : Y ⟶ fourierLine k := Over.homMk q (c.w.symm.trans p.w)
  let B : U ⟶ fourierPuncturedLine k := Over.homMk b (by
    change b ≫ puncturedLineInclusion k ≫ _ = _
    rw [← Category.assoc, ← cj.w, Category.assoc, ← c.w, p.w, j.w])
  have d : IsPullback B j (fourierPuncturedInclusion k) Q :=
    IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext cj.w.symm) cj.flip
  have : Smooth Q.left := MorphismProperty.of_isPullback c (inferInstanceAs (Smooth X.hom))
  rw [← hw]
  refine le_chartShriek π m i u j cu hcov ha ?_
  intro T _ _ _ a hd
  exact zeroPullKummerStar j B Q d n hζ₀ χ hχ A W hc hl a hd

end Langlands.Geometry.Perverse.WeightAmplification
