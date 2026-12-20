import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Extending natural maps on affine tests -/

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.NormalizationKernel

/-- A rule on affine schemes over `B` that is natural under all maps between them
comes from a unique morphism over `B`. -/
theorem extend_tests {B : Scheme.{u}} (T G : Over B)
    (c : ∀ (U : Over B) [IsAffine U.left], (U ⟶ T) → (U ⟶ G))
    (hc : ∀ (U V : Over B) [IsAffine U.left] [IsAffine V.left] (p : U ⟶ V) (q : V ⟶ T),
      c U (p ≫ q) = p ≫ c V q) :
    ∃! f : T ⟶ G, ∀ (U : Over B) [IsAffine U.left] (p : U ⟶ T), p ≫ f = c U p := by
  have compat (U V : Over B) [IsAffine U.left] [IsAffine V.left] (p : U ⟶ T) (q : V ⟶ T) :
      pullback.fst p.left q.left ≫ (c U p).left = pullback.snd p.left q.left ≫ (c V q).left := by
    let P := pullback p.left q.left
    let a := pullback.fst p.left q.left
    let b := pullback.snd p.left q.left
    have e : a ≫ p.left = b ≫ q.left := pullback.condition
    refine P.affineCover.hom_ext _ _ fun i => ?_
    let W := Over.mk (P.affineCover.f i ≫ a ≫ U.hom)
    have : IsAffine W.left := inferInstanceAs (IsAffine (Spec _))
    let l : W ⟶ U := Over.homMk (P.affineCover.f i ≫ a) (Category.assoc ..)
    let r : W ⟶ V := Over.homMk (P.affineCover.f i ≫ b) (by
      change (P.affineCover.f i ≫ b) ≫ V.hom = P.affineCover.f i ≫ a ≫ U.hom
      rw [Category.assoc, ← Over.w p, ← Over.w q, ← Category.assoc b, ← e, Category.assoc])
    have he : l ≫ p = r ≫ q := by
      apply Over.OverMorphism.ext
      change (P.affineCover.f i ≫ a) ≫ p.left = (P.affineCover.f i ≫ b) ≫ q.left
      rw [Category.assoc, Category.assoc, e]
    have h : l ≫ c U p = r ≫ c V q := by rw [← hc, ← hc, he]
    simpa only [Over.comp_left, Over.homMk_left, l, r, a, b, Category.assoc] using
      congrArg Over.Hom.left h
  let A (i : T.left.affineCover.I₀) := Over.mk (T.left.affineCover.f i ≫ T.hom)
  have ha (i : T.left.affineCover.I₀) : IsAffine (A i).left := inferInstanceAs (IsAffine (Spec _))
  let ι (i : T.left.affineCover.I₀) : A i ⟶ T := Over.homMk (T.left.affineCover.f i)
  let g := T.left.affineCover.glueMorphisms (fun i => (c (A i) (ι i)).left)
    (fun i j => compat (A i) (A j) (ι i) (ι j))
  have hg (i : T.left.affineCover.I₀) : T.left.affineCover.f i ≫ g = (c (A i) (ι i)).left :=
    T.left.affineCover.ι_glueMorphisms _ _ i
  let f : T ⟶ G := Over.homMk g (by
    refine T.left.affineCover.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, hg, Over.w]
    rfl)
  refine ⟨f, ?_, ?_⟩
  · intro U _ p
    apply Over.OverMorphism.ext
    refine Scheme.Cover.hom_ext (T.left.affineCover.pullback₁ p.left) _ _ fun i => ?_
    change T.left.affineCover.I₀ at i
    change pullback.fst p.left (T.left.affineCover.f i) ≫ p.left ≫ g =
      pullback.fst p.left (T.left.affineCover.f i) ≫ (c U p).left
    rw [pullback.condition_assoc, hg]
    exact (compat U (A i) p (ι i)).symm
  · intro f' hf'
    apply Over.OverMorphism.ext
    refine T.left.affineCover.hom_ext _ _ fun i => ?_
    exact (congrArg Over.Hom.left (hf' (A i) (ι i))).trans (hg i).symm

end Langlands.AlgebraicGeometry.NormalizationKernel
