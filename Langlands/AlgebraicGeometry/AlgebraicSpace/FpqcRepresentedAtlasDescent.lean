import Langlands.AlgebraicGeometry.AlgebraicSpace.DiagonalEqualizer
import Langlands.AlgebraicGeometry.AlgebraicSpace.FppfQuotientRepresentability
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceMorphismBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Scheme representability from an atlas descended along an fpqc cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

/-- A presheaf with representably closed diagonal separates sections along a
faithfully flat quasi-compact map of tests. -/
theorem eq_of_fpqc_restriction_eq {S : Scheme.{u}} {F : Presheaf S}
    (hF : IsClosedImmersion (Limits.diag F)) {T T' : Over S} (p : T' ⟶ T)
    [Flat p.left] [Surjective p.left] [QuasiCompact p.left]
    {x y : F.obj (op T)} (hxy : F.map p.op x = F.map p.op y) : x = y := by
  obtain ⟨E, j, hj, hjc⟩ := exists_representsEqualizer_of_relative_diag hF x y
  obtain ⟨v, hv⟩ := (hj p).mpr hxy
  have : _root_.AlgebraicGeometry.IsClosedImmersion j.left := hjc
  have hv' : v.left ≫ j.left = p.left := congrArg Over.Hom.left hv
  have hrel : ∀ {Z : Scheme.{u}} (a b : Z ⟶ T'.left),
      a ≫ p.left = b ≫ p.left → a ≫ v.left = b ≫ v.left := by
    intro Z a b hab
    apply (cancel_mono j.left).mp
    simpa only [Category.assoc, hv'] using hab
  let l := EffectiveEpi.desc p.left v.left hrel
  have hl : p.left ≫ l = v.left := EffectiveEpi.fac _ _ _
  have hlj : l ≫ j.left = 𝟙 T.left := by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc, hl, hv', Category.comp_id]
  let w : T ⟶ E := Over.homMk l (by rw [← Over.w j, ← Category.assoc, hlj, Category.id_comp])
  have heq := (hj (𝟙 T)).mp ⟨w, Over.OverMorphism.ext hlj⟩
  simpa using heq

variable {S S' : Scheme.{u}} (p : S' ⟶ S)

private theorem restrictAtlas_comp_yoneda {F : Presheaf S} {W T : Over S}
    (a : (schemeYoneda S).obj W ⟶ F) (z : T ⟶ W) :
    restrictAtlas p ((schemeYoneda S).map z ≫ a) =
      (schemeYoneda S').map ((Over.pullback p).map z) ≫ restrictAtlas p a := by
  simpa using restrictAtlas_square p ((schemeYoneda S).map z ≫ a) a z (𝟙 F) (by simp)

private theorem restrictAtlas_injective [Flat p] [Surjective p] [QuasiCompact p]
    {F : Presheaf S} (hF : IsClosedImmersion (Limits.diag F)) (T : Over S) :
    Function.Injective (fun a : (schemeYoneda S).obj T ⟶ F => restrictAtlas p a) := by
  intro a b hab
  let T' := (Over.pullback p).obj T
  let q := (Over.mapPullbackAdj p).counit.app T
  have hqp : q.left = pullback.fst T.hom p := by simp [q]
  have hq : (schemeYonedaBaseChangeIso p T).hom.app (op T') (ULift.up (𝟙 T')) =
      ULift.up q := congrArg ULift.up ((Over.mapPullbackAdj p).homEquiv_symm_id T)
  have he := types_congr_hom (NatTrans.congr_app hab (op T'))
    (show ULift.{u + 1} (T' ⟶ T') from ULift.up (𝟙 T'))
  change a.app _ ((schemeYonedaBaseChangeIso p T).hom.app _ (ULift.up (𝟙 T'))) =
    b.app _ ((schemeYonedaBaseChangeIso p T).hom.app _ (ULift.up (𝟙 T'))) at he
  rw [hq, schemeYoneda_app_up, schemeYoneda_app_up] at he
  have : Flat q.left := by rw [hqp]; infer_instance
  have : Surjective q.left := by rw [hqp]; infer_instance
  have : QuasiCompact q.left := by rw [hqp]; infer_instance
  exact uliftYonedaEquiv.injective (eq_of_fpqc_restriction_eq hF q he)

private theorem isPullback_overPullback_map_fst {U V : Over S} (f : U ⟶ V) :
    IsPullback ((Over.pullback p).map f).left (pullback.fst U.hom p)
      (pullback.fst V.hom p) f.left := by
  have ho : IsPullback (pullback.fst U.hom p)
      (((Over.pullback p).map f).left ≫ pullback.snd V.hom p)
      (f.left ≫ V.hom) p := by
    simpa only [Over.pullback_map_left, pullback.lift_snd, Over.w f] using
      (IsPullback.of_hasPullback U.hom p)
  have hw : pullback.fst U.hom p ≫ f.left =
      ((Over.pullback p).map f).left ≫ pullback.fst V.hom p := by
    simp only [Over.pullback_map_left, pullback.lift_fst]
  exact (ho.of_bot hw (IsPullback.of_hasPullback V.hom p)).flip

/-- A scheme whose pullback represents a separated algebraic space represents
it over the base if the represented atlas has descended to a scheme morphism. -/
theorem representableBy_of_descendedAtlas [Flat p] [Surjective p] [QuasiCompact p]
    (F : FppfSheaf S) (hF : IsClosedImmersion (Limits.diag F.obj))
    {W P : Over S} (a : (schemeYoneda S).obj W ⟶ F.obj) (ha : IsEtale a) (hs : IsSurjective a)
    (e : (schemeYoneda S').obj ((Over.pullback p).obj P) ≅ (restrictPresheaf p).obj F.obj)
    (f : W ⟶ P) (hf : (schemeYoneda S').map ((Over.pullback p).map f) ≫ e.hom = restrictAtlas p a) :
    Nonempty (F.obj.RepresentableBy P) := by
  let Y' := schemeYoneda S'
  let f' := (Over.pullback p).map f
  have hPB : IsPullback (𝟙 (Y'.obj ((Over.pullback p).obj W))) (Y'.map f')
      (restrictAtlas p a) e.hom :=
    IsPullback.of_horiz_isIso ⟨by simpa using hf.symm⟩
  have ha' : IsEtale (restrictAtlas p a) := relative_restrictAtlas _ ha
  have hs' : IsSurjective (restrictAtlas p a) := relative_restrictAtlas _ hs
  have hf'e : Etale f'.left := ha'.projection e.hom _ f' hPB
  have hf's : Surjective f'.left := hs'.projection e.hom _ f' hPB
  have hcart := isPullback_overPullback_map_fst p f
  have hfe : Etale f.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Etale.{u}) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    hcart ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hf'e
  have hfs : Surjective f.left := by
    constructor
    intro y
    obtain ⟨y', hy⟩ := (pullback.fst P.hom p).surjective y
    obtain ⟨x', hx⟩ := hf's.surj y'
    refine ⟨pullback.fst W.hom p x', ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hcart.w, Scheme.Hom.comp_apply, hx, hy]
  apply representableBy_of_fppf_quotient a f (isLocallySurjective_of_isEtale_isSurjective a ha hs)
  intro T x y
  let Y := schemeYoneda S
  have heq : a.app (op T) (ULift.up x) = a.app (op T) (ULift.up y) ↔
      Y.map x ≫ a = Y.map y ≫ a := by
    have eval (w : T ⟶ W) : a.app (op T) (ULift.up w) = uliftYonedaEquiv (Y.map w ≫ a) :=
      (schemeYoneda_app_up a w).trans (uliftYonedaEquiv_naturality a w.op)
    rw [eval x, eval y]
    exact uliftYonedaEquiv.injective.eq_iff
  rw [heq, ← (restrictAtlas_injective p hF T).eq_iff,
    restrictAtlas_comp_yoneda, restrictAtlas_comp_yoneda, ← hf]
  simp only [← Functor.map_comp_assoc, cancel_mono]
  rw [← (Over.pullback p).map_comp, ← (Over.pullback p).map_comp]
  exact ⟨fun h => (Over.pullback p).map_injective (Y'.map_injective h), fun h => by rw [h]⟩

end Langlands.AlgebraicGeometry.AlgebraicSpace
