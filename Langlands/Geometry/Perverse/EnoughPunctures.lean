import Langlands.Geometry.Perverse.CleanPhase
import Langlands.Geometry.Perverse.GoodPuncture

/-! # Producing a punctured line through a lift of any finite point -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

variable {k E : Type u} [Field k] [Field E]
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

private lemma translatedFamily (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ Spec (.of k)))
    (f : Spec (.of E) ⟶ Spec (.of k)) [IsFinite f] [Etale f] [Surjective f]
    (e : affineLine E ⟶ affineLine k)
    (ce : IsPullback e (affineLine E ↘ Spec (.of E)) (affineLine k ↘ Spec (.of k)) f) :
    ∃ (T V : Over (Spec (.of k))) (_ : LocallyOfFiniteType T.hom) (_ : QuasiCompact T.hom)
      (_ : IsSeparated T.hom) (_ : LocallyOfFiniteType V.hom) (_ : QuasiCompact V.hom)
      (_ : IsSeparated V.hom) (b : T ⟶ X) (a : V ⟶ Y) (r : V ⟶ T)
      (s : T.left ⟶ Spec (.of E)) (z : V.left ⟶ affineLine E),
      IsFinite b.left ∧ Etale b.left ∧ Surjective b.left ∧ IsPullback a r p b ∧
      s ≫ f = T.hom ∧ z ≫ e = a.left ≫ q ∧
      IsPullback r.left z s (affineLine E ↘ Spec (.of E)) := by
  let T := Over.mk (pullback.fst X.hom f ≫ X.hom)
  let b : T ⟶ X := Over.homMk (pullback.fst X.hom f) rfl
  let s : T.left ⟶ Spec (.of E) := pullback.snd X.hom f
  have cb : IsPullback b.left s X.hom f := IsPullback.of_hasPullback _ _
  have : IsFinite b.left := MorphismProperty.of_isPullback cb.flip ‹IsFinite f›
  have : Etale b.left := MorphismProperty.of_isPullback cb.flip ‹Etale f›
  have : Surjective b.left := MorphismProperty.of_isPullback cb.flip ‹Surjective f›
  have : LocallyOfFiniteType T.hom := by rw [← b.w]; infer_instance
  have : QuasiCompact T.hom := by rw [← b.w]; infer_instance
  have : IsSeparated T.hom := by rw [← b.w]; infer_instance
  obtain ⟨V, _, _, _, a, r, d⟩ := existsChange p b
  have ca : IsPullback a.left r.left p.left b.left := d.map (Over.forget _)
  have h := ca.paste_horiz c.flip
  rw [cb.w] at h
  refine ⟨T, V, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, b, a, r, s, _, ‹_›, ‹_›, ‹_›, d,
    cb.w.symm.trans b.w, ?_, (h.of_right' ce).flip⟩
  exact ce.lift_fst _ _ _

private lemma puncturedOpen (z : Y.left ⟶ affineLine E) :
    ∃ (U : Over (Spec (.of k))) (_ : LocallyOfFiniteType U.hom) (_ : QuasiCompact U.hom)
      (_ : IsSeparated U.hom) (j : U ⟶ Y) (u : U.left ⟶ (fourierPuncturedLine E).left),
      IsOpenImmersion j.left ∧ IsAffineHom j.left ∧ IsPullback j.left u z (puncturedLineInclusion E) := by
  let m := puncturedLineInclusion E
  let U := Over.mk (pullback.fst z m ≫ Y.hom)
  let j : U ⟶ Y := Over.homMk (pullback.fst z m) rfl
  let u : U.left ⟶ (fourierPuncturedLine E).left := pullback.snd z m
  have c : IsPullback j.left u z m := IsPullback.of_hasPullback _ _
  have : IsOpenImmersion j.left := MorphismProperty.of_isPullback c.flip
    (inferInstanceAs (IsOpenImmersion (puncturedLineInclusion E)))
  have : IsAffineHom j.left := MorphismProperty.of_isPullback c.flip
    (inferInstanceAs (IsAffineHom ((affineLine E).basicOpen (lineCoordinate E)).ι))
  exact ⟨U, by rw [← j.w]; infer_instance, by rw [← j.w]; infer_instance,
    by rw [← j.w]; infer_instance, j, u, ‹_›, ‹_›, c⟩

variable [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]

omit [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] in
private lemma existsCleanPoint (p : Y ⟶ X) (q : Y.left ⟶ affineLine k)
    (c : IsPullback p.left q X.hom (affineLine k ↘ Spec (.of k)))
    (A : Db ℓ Y.left) (y : Y.left.finitePoints) (F : Set X.left) (hf : F.Finite) :
    ∃ d : (affineLine k).finitePoints, 2 < Nat.card ((affineLine k).residueField d.1) ∧
      q y.1 ≠ d.1 ∧ ∀ x ∈ F, CleanAt p (q ⁻¹' {d.1}) A x := by
  obtain ⟨d, hd, hy, h⟩ := exists_goodPuncture p q c A y F hf
  refine ⟨d, hd, hy, ?_⟩
  intro x hx
  obtain ⟨S, D, _, _, _, _, _, _, i, g, r, W, hi, hs, hr, sq, hw, hl⟩ := h x hx
  exact ⟨S, D, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, i, g, r, W, hi, hs, hr, sq, hw,
    Langlands.ProEtale.isDualizable_of_bounded_of_isLocallyFree ℓ _
      ((pull ℓ W.ι).obj ((pull ℓ g.left).obj A)).property.1 hl⟩

variable [Fact (ringChar k ≠ ℓ)]

set_option maxHeartbeats 2200000 in
lemma enoughPunctures (ψ : AddChar k (PadicAlgCl ℓ)) : EnoughPunctures ψ := by
  intro X Y _ _ _ _ _ _ p q c A y
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have hf := (finite_criticalSupport Y.hom A.property.1).image p.left
  obtain ⟨d, hd, hy, h⟩ := existsCleanPoint p q c A.obj y _ hf
  obtain ⟨E, _, _, f, e, hE, he, _, _, _, ce, hz⟩ := translatedPuncture d hd
  have : Fact (ringChar E).Prime := ⟨CharP.prime_ringChar E⟩
  have : Fact (ringChar E ≠ ℓ) := ⟨he ▸ (Fact.out : ringChar k ≠ ℓ)⟩
  obtain ⟨T, V, _, _, _, _, _, _, b, a, r, s, z, _, _, _, sq, hs, hez, cr⟩ :=
    translatedFamily p q c f e ce
  have ca : IsPullback a.left r.left p.left b.left := sq.map (Over.forget _)
  have : IsFinite a.left := MorphismProperty.of_isPullback ca.flip ‹IsFinite b.left›
  have : Surjective a.left := MorphismProperty.of_isPullback ca.flip ‹Surjective b.left›
  obtain ⟨U, _, _, _, j, u, _, _, cj⟩ := puncturedOpen (Y := V) z
  obtain ⟨n, _, ζ, χ, hζ, hχ⟩ := existsKummerCharacter E hE ℓ
  let K := boundedConstructibleKummerLine E ℓ n hζ χ
  have hm : Set.MapsTo a.left (z ⁻¹' (Set.range (puncturedLineInclusion E))ᶜ) (q ⁻¹' {d.1}) := by
    intro v hv
    change (a.left ≫ q) v = d.1
    rw [← hez]
    exact hz _ hv
  refine ⟨T, V, U, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, b, a, r, j, (pull ℓ u).obj K,
    ‹_›, ‹_›, ca, ‹_›, ‹_›, ?_, (kummerTrivialOnCover E ℓ n hζ χ).pull u, ?_⟩
  · obtain ⟨v, hv⟩ := a.left.surjective y.1
    have hj : v ∈ Set.range j.left.base := by
      rw [Scheme.range_snd_of_isPullback cj.flip]
      by_contra hn
      exact hy (hv ▸ (show q (a.left v) = d.1 from hm hn))
    obtain ⟨w, hw⟩ := hj
    exact ⟨w, (congrArg a.left hw).trans hv⟩
  · have c₀ := ca.flip.paste_vert c
    rw [b.w] at c₀
    apply phaseUpper_of_clean ψ f s hs r z cr _ c₀ j u cj n hζ χ hχ _
      (le_pull_integral ℓ a.left A.obj 0 A.property.1)
    rintro _ ⟨v, hv, rfl⟩
    exact CleanAt.pullback sq (h _ ⟨a.left v, criticalSupport_integral a.left A.obj hv,
      congrArg (fun m : V.left ⟶ X.left ↦ m v) ca.w⟩) hm

end Langlands.Geometry.Perverse.WeightAmplification
