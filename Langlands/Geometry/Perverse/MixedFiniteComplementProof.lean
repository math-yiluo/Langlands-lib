import Langlands.Geometry.Perverse.MixedFiniteComplement
import Langlands.Geometry.Perverse.FiniteWeightDetectionProof
import Langlands.Geometry.Perverse.WeilMixedProof

/-! # Localization of mixedness and its application to duals -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {ι : PadicAlgCl ℓ →+* ℂ}
  {U X : Scheme.{u}} [U.Over (Spec (.of k))] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (U ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k))]

private lemma openDualIso [QuasiCompact (U ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))]
    (K : WeilComplex k ℓ X) :
    Nonempty ((WeilComplex.upperStar j).obj (weilDual K) ≅
      weilDual ((WeilComplex.upperStar j).obj K)) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) j
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (U ↘ Spec (.of k))
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriek_iso_extensionByZero (k₀ := k) (l := ℓ) j
  let adj := (WeilComplex.extensionByZeroUpperStarAdjunction j).ofNatIsoLeft e.symm
  obtain ⟨d⟩ := WeilComplex.nonempty_upperShriek_verdierDual_iso j K
  exact ⟨(adj.rightAdjointUniq
    (WeilComplex.derivedLowerShriekUpperShriekAdjunction j)).app (weilDual K) ≪≫ d⟩

variable {Z Y : Scheme.{u}} [Z.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (Z ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
  (i : Z ⟶ X) [IsClosedImmersion i] [i.IsOver (Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsSeparated f] [LocallyOfFiniteType f]
  [QuasiCompact f] [IsFinite (i ≫ f)] (hij : IsCompl (Set.range j.base) (Set.range i.base))

include i hij in
private lemma finiteComplementBound (K : WeilComplex k ℓ X) (a b : ℝ)
    (ha : ((WeilComplex.upperStar j).obj K).IsMixedOfWeightsAtMost ι a)
    (hb : ((WeilComplex.derivedLowerShriek k ℓ f).obj K).IsMixedOfWeightsAtMost ι b) :
    K.IsMixedOfWeightsAtMost ι (max (a + 1) b) := by
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ :=
    WeilComplex.exists_distTriang_derivedLowerShriek_openClosed j i hij f K
  -- Rotation puts the closed term between the total direct image and the shifted open term.
  have h₁ := ((ha.derivedLowerShriek (j ≫ f)).of_iso e₁.symm).shift 1
  rw [Int.cast_one] at h₁
  have h₃ : T.obj₃.IsMixedOfWeightsAtMost ι (max (a + 1) b) :=
    .of_distTriang _ (rot_of_distTriang T hT)
      ((hb.of_iso e₂.symm).mono_weight (le_max_right _ _)) (h₁.mono_weight (le_max_left _ _))
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriekIsoDerivedLowerStar (i ≫ f)
    ((WeilComplex.upperStar i).obj K)
  have hi := ((finiteWeightDetection k ℓ ι Z Y (i ≫ f)).2.2.1 _ _).mp (h₃.of_iso (e₃ ≪≫ e))
  exact .of_openClosed hij
    (.derivedLowerShriek_of_isOpenImmersion j (ha.mono_weight
      (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _))))
    (.derivedLowerStar_of_isClosedImmersion i hi)

include i hij in
private lemma mixedFiniteIff (K : WeilComplex k ℓ X) :
    WeilMixed ι K ↔ WeilMixed ι ((WeilComplex.upperStar j).obj K) ∧
      WeilMixed ι ((WeilComplex.derivedLowerShriek k ℓ f).obj K) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨⟨w, hw.upperStar j⟩, ⟨w, hw.derivedLowerShriek f⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨_, finiteComplementBound j i f hij K a b ha hb⟩

/-- Localize along a complement finite over the base. For a proper map the same
criterion tests the dual by the duals of the restriction and the direct image. -/
theorem mixedFiniteComplement : MixedFiniteComplementStatement.{u} := by
  intro k _ _ ℓ _ _ ι U X _ _ _ _ _ _ _ _ j _ _ _ K
  refine ⟨openDualIso j K, ?_⟩
  intro Z Y _ _ _ _ _ _ i _ _ f _ _ _ _ _ hij
  refine ⟨finiteComplementBound j i f hij K, mixedFiniteIff j i f hij K, ?_⟩
  intro _
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (Y ↘ Spec (.of k))
  obtain ⟨e⟩ := openDualIso j K
  obtain ⟨d⟩ := WeilComplex.nonempty_verdierDual_derivedLowerShriek_iso f K
  obtain ⟨p⟩ := WeilComplex.nonempty_derivedLowerShriekIsoDerivedLowerStar f (weilDual K)
  exact (mixedFiniteIff j i f hij (weilDual K)).trans
    (and_congr ((WeilMixed ι).prop_iff_of_iso e) ((WeilMixed ι).prop_iff_of_iso (p ≪≫ d.symm)))

end Langlands.Geometry.Perverse
