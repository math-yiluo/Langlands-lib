import Langlands.Geometry.Perverse.MixedExceptionalFiber
import Langlands.Geometry.Perverse.MixedLocalityProof
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Excluding finite exceptional fibres by proper direct image -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

private lemma restrictFiniteSmaller {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    {V T : Y.Opens} (h : V ≤ T) [IsFinite (g ∣_ T)] : IsFinite (g ∣_ V) := by
  have sq : IsPullback (g ∣_ V) (Z.homOfLE (g.preimage_mono h)) (Y.homOfLE h) (g ∣_ T) := by
    refine IsPullback.of_bot ?_ (morphismRestrict_homOfLE g V T h) (isPullback_morphismRestrict g T)
    simpa only [Scheme.homOfLE_ι] using isPullback_morphismRestrict g V
  exact MorphismProperty.of_isPullback sq.flip inferInstance

private lemma restrictCompl {Z X : Scheme.{u}} (i : Z ⟶ X) (U B : X.Opens)
    (hi : Set.range i = (U : Set X)ᶜ) :
    IsCompl (Set.range (B.ι ⁻¹ᵁ U).ι.base) (Set.range (i ∣_ B).base) := by
  have hr : Set.range (i ∣_ B) = (↑(B.ι ⁻¹ᵁ U) : Set B.toScheme)ᶜ := by
    ext x
    change _ ↔ x.val ∈ (U : Set X)ᶜ
    rw [← hi]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, (morphismRestrict_base_coe i B z).symm⟩
    · rintro ⟨z, hz⟩
      have hz' : i z ∈ B := hz.symm ▸ x.2
      exact ⟨⟨z, hz'⟩, Subtype.ext ((morphismRestrict_base_coe i B _).trans hz)⟩
  rw [Scheme.Opens.range_ι, hr]
  exact isCompl_compl

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  (ι : PadicAlgCl ℓ →+* ℂ) (K : WeilComplex k ℓ X)

private def mixedOpen : X.Opens where
  carrier := {x | WeilMixedNear ι x K}
  is_open' := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨W, hx, hW⟩
    exact ⟨W, fun y hy ↦ ⟨W, hy, hW⟩, W.isOpen, hx⟩

private lemma mixedOnOpen : WeilMixed ι ((WeilComplex.upperStar (mixedOpen ι K).ι).obj K) := by
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  let U := mixedOpen ι K
  have : QuasiCompact (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  have : IsSeparated (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  apply ((mixedLocality k ℓ ι U.toScheme).2.1 _).mpr
  intro x
  obtain ⟨W, hx, hW⟩ := show WeilMixedNear ι x.val K from x.2
  let V := U.ι ⁻¹ᵁ W
  exact ⟨V, hx, (WeilMixed ι).prop_of_iso ((WeilComplex.upperStarCompIso V.ι U.ι).app K)
    (mixed_of_range_subset (V.ι ≫ U.ι) (by rintro _ ⟨z, rfl⟩; exact z.2) hW)⟩

variable [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f]

set_option maxHeartbeats 1800000 in
private lemma mixedOverFiber (y : Y)
    (h : WeilMixedNear ι y ((WeilComplex.derivedLowerShriek k ℓ f).obj K))
    (he : (mixedExceptional ι K ∩ f ⁻¹' {y}).Finite) :
    ∃ V : Y.Opens, y ∈ V ∧ WeilMixed ι ((WeilComplex.upperStar (f ⁻¹ᵁ V).ι).obj K) := by
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  have := isNoetherian_of_locallyOfFiniteType (Y ↘ Spec (.of k))
  let U := mixedOpen ι K
  let I := Scheme.IdealSheafData.vanishingIdeal U.compl
  let i := I.subschemeι
  let : I.subscheme.Over (Spec (.of k)) := ⟨i ≫ X ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ X ↘ Spec (.of k)))
  have : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hi : Set.range i = (U : Set X)ᶜ := by
    unfold i
    rw [I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hf : ((i ≫ f) ⁻¹' {y}).Finite := by
    refine Set.Finite.of_injOn ?_ i.isClosedEmbedding.injective.injOn he
    intro z hz
    exact ⟨show i z ∈ (U : Set X)ᶜ from hi ▸ Set.mem_range_self z, hz⟩
  obtain ⟨T, hyT, ht⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton (i ≫ f) y hf
  obtain ⟨W, hyW, hW⟩ := h
  let V := T ⊓ W
  refine ⟨V, ⟨hyT, hyW⟩, ?_⟩
  let B := f ⁻¹ᵁ V
  let A := B.ι ⁻¹ᵁ U
  have : QuasiCompact (V.toScheme ↘ Spec (.of k)) := by rw [← comp_over V.ι]; infer_instance
  have : IsSeparated (V.toScheme ↘ Spec (.of k)) := by rw [← comp_over V.ι]; infer_instance
  have : QuasiCompact (B.toScheme ↘ Spec (.of k)) := by rw [← comp_over B.ι]; infer_instance
  have : IsSeparated (B.toScheme ↘ Spec (.of k)) := by rw [← comp_over B.ι]; infer_instance
  have : QuasiCompact (A.toScheme ↘ Spec (.of k)) := by rw [← comp_over A.ι]; infer_instance
  have : IsSeparated (A.toScheme ↘ Spec (.of k)) := by rw [← comp_over A.ι]; infer_instance
  have : (i ∣_ B).IsOver (Spec (.of k)) := by
    rw [Scheme.Hom.isOver_iff, ← comp_over B.ι, ← Category.assoc, morphismRestrict_ι,
      Category.assoc, comp_over, comp_over]
  have : (f ∣_ V).IsOver (Spec (.of k)) := by
    rw [Scheme.Hom.isOver_iff, ← comp_over V.ι, ← Category.assoc, morphismRestrict_ι,
      Category.assoc, comp_over, comp_over]
  have hf' := restrictFiniteSmaller (i ≫ f) (show V ≤ T from inf_le_left)
  have : IsFinite (i ∣_ B ≫ f ∣_ V) := by
    rw [morphismRestrict_comp] at hf'
    exact hf'
  refine ((mixedFiniteComplement k ℓ ι _ _ A.ι ((WeilComplex.upperStar B.ι).obj K)).2
    _ _ (i ∣_ B) (f ∣_ V) (restrictCompl i U B hi)).2.1.mpr ⟨?_, ?_⟩
  · exact (WeilMixed ι).prop_of_iso ((WeilComplex.upperStarCompIso A.ι B.ι).app K)
      (mixed_of_range_subset (A.ι ≫ B.ι) (by rintro _ ⟨z, rfl⟩; exact z.2) (mixedOnOpen ι K))
  · obtain ⟨e⟩ := WeilComplex.nonempty_upperStar_derivedLowerShriek_iso (k₀ := k) (l := ℓ)
      (isPullback_morphismRestrict f V).flip
    have hV := mixed_of_range_subset (U := W) (ι := ι)
      (K := (WeilComplex.derivedLowerShriek k ℓ f).obj K) V.ι
      (by rw [V.range_ι]; exact (show V ≤ W from inf_le_right)) hW
    exact (WeilMixed ι).prop_of_iso (e.app K) hV

/-- For a proper map, local mixedness of the direct image excludes a finite nonempty
exceptional fibre. -/
theorem mixedExceptionalFiber : MixedExceptionalFiberStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ _ K
  refine ⟨(mixedOpen ι K).isOpen.isClosed_compl, ?_, ?_⟩
  · rw [(mixedLocality k ℓ ι X).2.1 K]
    simp [mixedExceptional, Set.eq_empty_iff_forall_notMem]
  intro Y _ _ _ _ f _ _
  refine ⟨mixedOverFiber ι K f, ?_⟩
  intro _ hK he
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (Y ↘ Spec (.of k))
  obtain ⟨d⟩ := WeilComplex.nonempty_verdierDual_derivedLowerShriek_iso f K
  obtain ⟨p⟩ := WeilComplex.nonempty_derivedLowerShriekIsoDerivedLowerStar f (weilDual K)
  have hn := (mixedLocality k ℓ ι Y).2.2 _ ((weilMixed k ℓ ι X).2.2.2 Y f K hK)
  obtain ⟨V, hy, hV⟩ := mixedOverFiber ι (weilDual K) f (genericPoint Y)
    ((WeilMixedNear ι (genericPoint Y)).prop_of_iso (d ≪≫ p.symm) hn) he
  rintro ⟨x, hx, hxy⟩
  exact hx ⟨f ⁻¹ᵁ V, show f x ∈ V by rw [hxy]; exact hy, hV⟩

end Langlands.Geometry.Perverse
