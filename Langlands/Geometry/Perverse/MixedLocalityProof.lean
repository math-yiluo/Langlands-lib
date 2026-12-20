import Langlands.Geometry.Perverse.MixedLocality
import Langlands.Geometry.Perverse.MixedGenerationProof
import Langlands.Geometry.Perverse.MixedFiniteComplementProof
import Langlands.Geometry.Perverse.SmoothPurityProof
import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory

/-! # Mixedness on neighbourhoods and duality at the generic point -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated Opposite
open ZeroObject
open scoped CategoryTheory.Obj CategoryTheory.Pretriangulated.Opposite

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  {ι : PadicAlgCl ℓ →+* ℂ} {x : X}

instance WeilMixedNear.closedIso :
    (WeilMixedNear (k := k) ι x).IsClosedUnderIsomorphisms where
  of_iso e h := by
    obtain ⟨U, hx, hU⟩ := h
    exact ⟨U, hx, (WeilMixed ι).prop_of_iso ((WeilComplex.upperStar U.ι).mapIso e) hU⟩

variable [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]

/-- Any pullback with image inside an open of mixedness is mixed. -/
lemma mixed_of_range_subset {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X) [f.IsOver (Spec (.of k))]
    {K : WeilComplex k ℓ X} {U : X.Opens} (h : Set.range f ⊆ U)
    (hU : WeilMixed ι ((WeilComplex.upperStar U.ι).obj K)) :
    WeilMixed ι ((WeilComplex.upperStar f).obj K) := by
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  have : QuasiCompact (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  have : IsSeparated (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  have hf : Set.range f ⊆ Set.range U.ι := by rw [U.range_ι]; exact h
  let g := IsOpenImmersion.lift U.ι f hf
  have he : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : g.IsOver (Spec (.of k)) := by
    rw [Scheme.Hom.isOver_iff, ← comp_over U.ι, ← Category.assoc, he, comp_over]
  obtain ⟨w, hw⟩ := hU
  have hg := (finiteWeightDetection k ℓ ι Y U.toScheme g).1 _ w hw
  exact ⟨w, hg.of_iso (((WeilComplex.upperStarCompIso g U.ι).symm ≪≫
    WeilComplex.upperStarCongrIso he).app K)⟩

private lemma restrictSmaller {K : WeilComplex k ℓ X} {U V : X.Opens} (h : V ≤ U)
    (hU : WeilMixed ι ((WeilComplex.upperStar U.ι).obj K)) :
    WeilMixed ι ((WeilComplex.upperStar V.ι).obj K) :=
  mixed_of_range_subset V.ι (by rw [V.range_ι]; exact h) hU

instance WeilMixedNear.triangulated :
    (WeilMixedNear (k := k) ι x).IsTriangulated where
  exists_zero := by
    let U : X.Opens := ⊤
    exact ⟨0, isZero_zero _, U, trivial,
      (WeilMixed ι).prop_of_isZero ((WeilComplex.upperStar U.ι).map_isZero (isZero_zero _))⟩
  isStableUnderShiftBy n := by
    refine ⟨fun K ⟨U, hx, hU⟩ ↦ ⟨U, hx, ?_⟩⟩
    exact (WeilMixed ι).prop_of_iso (((WeilComplex.upperStar U.ι).commShiftIso n).symm.app K)
      ((WeilMixed ι).le_shift n _ hU)
  ext₂' T ht h₁ h₃ := by
    obtain ⟨U, hx, hU⟩ := h₁
    obtain ⟨V, hy, hV⟩ := h₃
    let W := U ⊓ V
    let F := WeilComplex.upperStar (k₀ := k) (l := ℓ) W.ι
    exact ⟨T.obj₂, ⟨W, ⟨hx, hy⟩, (WeilMixed ι).ext_of_isTriangulatedClosed₂
      (F.mapTriangle.obj T) (F.map_distinguished T ht)
      (restrictSmaller inf_le_left hU) (restrictSmaller inf_le_right hV)⟩, ⟨Iso.refl _⟩⟩

open TopologicalSpace in
set_option maxHeartbeats 1600000 in
private lemma mixed_of_near (K : WeilComplex k ℓ X) (hK : ∀ x : X, WeilMixedNear ι x K) :
    WeilMixed ι K := by
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  -- Keep all closed immersions with image in C in the induction hypothesis.
  have aux : ∀ (C : Closeds X) (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
      [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
      [IsSeparated (Y ↘ Spec (.of k))] (g : Y ⟶ X) [IsClosedImmersion g]
      [g.IsOver (Spec (.of k))], Set.range g ⊆ C → WeilMixed ι ((WeilComplex.upperStar g).obj K) := by
    intro C
    induction C using WellFoundedLT.induction with
    | ind C ih =>
    intro Y _ _ _ _ g _ _ hg
    cases isEmpty_or_nonempty Y
    · exact ⟨0, fun _ ↦ WeilSheaf.isMixedOfWeightsAtMost_of_isEmpty _ _⟩
    have := isNoetherian_of_locallyOfFiniteType (Y ↘ Spec (.of k))
    let y : Y := Classical.choice inferInstance
    obtain ⟨U, hy, hU⟩ := hK (g y)
    let V : Y.Opens := g ⁻¹ᵁ U
    let I := Scheme.IdealSheafData.vanishingIdeal V.compl
    let i := I.subschemeι
    let : I.subscheme.Over (Spec (.of k)) := ⟨i ≫ Y ↘ Spec (.of k)⟩
    have : LocallyOfFiniteType (I.subscheme ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (i ≫ Y ↘ Spec (.of k)))
    have : QuasiCompact (I.subscheme ↘ Spec (.of k)) :=
      inferInstanceAs (QuasiCompact (i ≫ Y ↘ Spec (.of k)))
    have : IsSeparated (I.subscheme ↘ Spec (.of k)) :=
      inferInstanceAs (IsSeparated (i ≫ Y ↘ Spec (.of k)))
    have : i.IsOver (Spec (.of k)) := ⟨rfl⟩
    have hc : IsCompl (Set.range V.ι.base) (Set.range i.base) := by
      unfold i
      rw [V.range_ι, I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact isCompl_compl
    let B : Closeds X := ⟨Set.range (i ≫ g), (i ≫ g).isClosedEmbedding.isClosed_range⟩
    have hlt : B < C := by
      refine lt_of_le_not_ge (fun _ ⟨z, hz⟩ ↦ hg ⟨i z, hz⟩) fun h ↦ ?_
      obtain ⟨z, hz⟩ := h (hg ⟨y, rfl⟩)
      have hi : i z = y := g.isClosedEmbedding.injective hz
      exact Set.disjoint_left.1 hc.disjoint ⟨⟨y, hy⟩, rfl⟩ ⟨z, hi⟩
    refine ((weilMixed k ℓ ι Y).2.2.1 _ _ V.ι i hc _).mpr ⟨?_, ?_⟩
    · exact (WeilMixed ι).prop_of_iso ((WeilComplex.upperStarCompIso V.ι g).app K)
        (mixed_of_range_subset (V.ι ≫ g) (by rintro _ ⟨z, rfl⟩; exact z.2) hU)
    · exact (WeilMixed ι).prop_of_iso ((WeilComplex.upperStarCompIso i g).app K)
        (ih B hlt _ (i ≫ g) subset_rfl)
  exact (WeilMixed ι).prop_of_iso ((WeilComplex.upperStarIdIso X).app K)
    (aux ⊤ X (𝟙 X) (Set.subset_univ _))

omit [Finite k] in
private lemma relativeDimSmooth {Y : Scheme.{u}} (a : Y ⟶ Spec (.of k))
    [Smooth a] [QuasiCompact a] [IrreducibleSpace Y] :
    ∃ d : ℕ, SmoothOfRelativeDimension d a := by
  have ht := (topologicalKrullDim_lt_top_of_finiteType a).ne
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot (by simp) (topologicalKrullDim_nonneg (X := Y)))
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp (show e ≠ ⊤ by rintro rfl; exact ht he.symm)
  exact ⟨d, (smoothOfRelativeDimension_iff_topologicalKrullDim_eq a d).mpr he.symm⟩

private lemma genericDualSheaf [AlgebraicGeometry.IsIntegral X]
    (G : WeilSheaf k ℓ X) (v : ℝ) (hp : G.IsPunctuallyPureOfWeight ι v) :
    WeilMixedNear ι (genericPoint X) (weilDual (WeilSheaf.toComplex.obj G)) := by
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  obtain ⟨V, _, _, hr, hl⟩ := WeilSheaf.exists_opens_smooth_irreducibleSpace_isLisse G
  have : QuasiCompact (V.toScheme ↘ Spec (.of k)) := by rw [← comp_over V.ι]; infer_instance
  have : IsSeparated (V.toScheme ↘ Spec (.of k)) := by rw [← comp_over V.ι]; infer_instance
  have : IrreducibleSpace V.toScheme := hr
  obtain ⟨d, _⟩ := relativeDimSmooth (V.toScheme ↘ Spec (.of k))
  obtain ⟨x, hx⟩ := (show (V : Set X).Nonempty from Set.nonempty_coe_sort.mp hr.toNonempty)
  refine ⟨V, (genericPoint_specializes x).mem_open V.isOpen hx, -v, ?_⟩
  obtain ⟨e⟩ := (mixedFiniteComplement k ℓ ι _ _ V.ι (WeilSheaf.toComplex.obj G)).1
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ)
    (V.toScheme ↘ Spec (.of k))
  let D := WeilComplex.verdierDual k ℓ V.toScheme
  have h := (weilPure_of_lisse d hl (hp.upperStar V.ι)).2
  exact WeilComplex.IsMixedOfWeightsAtMost.of_iso
    (D.mapIso (WeilComplex.upperStarToComplexIso V.ι G).op ≪≫ e.symm) h

/-- Mixedness is Zariski local. On an integral scheme the dual of a mixed
complex is mixed on a neighbourhood of the generic point. -/
theorem mixedLocality : MixedLocalityStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ _
  refine ⟨fun x ↦ ⟨inferInstance, inferInstance⟩, fun K ↦ ⟨?_, mixed_of_near K⟩, ?_⟩
  · rintro ⟨w, hw⟩ x
    have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
    exact ⟨⊤, trivial, w, hw.upperStar (⊤ : X.Opens).ι⟩
  · intro _ K hK
    have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
    obtain ⟨c, h⟩ := WeilComplex.exists_commShift_isTriangulated_verdierDual k ℓ X
    let P := (WeilMixedNear (k := k) ι (genericPoint X)).inverseImage
      (WeilComplex.verdierDual k ℓ X)
    exact (mixedGeneration k ℓ ι X K).2.2.mp hK P.unop genericDualSheaf

end Langlands.Geometry.Perverse
