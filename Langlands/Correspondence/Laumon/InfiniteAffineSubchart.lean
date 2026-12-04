import Langlands.Correspondence.Laumon.InfiniteKernelIntegralModel
import Langlands.Correspondence.Laumon.ChartSpecializationRestriction

/-!
# The affine subchart of the chart at infinity

The chart at `∞'` of the Fourier transform is `X = ℙ¹_{D'} ×_{D'} T_∞'`, the base change of the
projection `ℙ¹_{D'} = D × D' ⟶ D'` to the trait `T_∞'` at `∞'`. Its open subscheme over the source
affine line `A ⊆ D` is the base change `X₁ = 𝔸¹_{D'} ×_{D'} T_∞'` of `𝔸¹_{D'} = A × D' ⟶ D'`. This
file defines the open immersion `X₁ ↪ X` and identifies the special fibre of the strict chart of
`X₁` with the open `A × s̄_∞'` of `infiniteFourierLisseSpecialOpen`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The projection `𝔸¹_{D'} = A × D' ⟶ D'`. -/
abbrev infiniteAffineProjection :
    𝔸(PUnit.{u + 1}; (fourierDualCompletion k).left) ⟶ (fourierDualCompletion k).left :=
  𝔸(PUnit.{u + 1}; (fourierDualCompletion k).left) ↘ (fourierDualCompletion k).left

/-- The affine subchart `X₁ = 𝔸¹_{D'} ×_{D'} T_∞'` of the chart at infinity. -/
abbrev infiniteAffineChart : Scheme.{u} :=
  pullback (infiniteAffineProjection k) (infiniteFourierTargetTrait k)

/-- The chart `𝔸¹_{D'} ↪ ℙ¹_{D'}` lies over `D'`. -/
theorem infiniteKernelSourceChart_comp_projection :
    infiniteKernelSourceChart k ≫ infiniteFourierProjection k = infiniteAffineProjection k :=
  ProjectiveLine.affineChart_over _

instance : IsOpenImmersion (infiniteKernelSourceChart k) :=
  inferInstanceAs (IsOpenImmersion (ProjectiveLine.affineChart (fourierDualCompletion k).left))

/-- The open immersion `X₁ ↪ X` of the affine subchart into the chart at infinity. -/
def infiniteAffineChartMap : infiniteAffineChart k ⟶
    pullback (infiniteFourierProjection k) (infiniteFourierTargetTrait k) :=
  pullback.map (infiniteAffineProjection k) (infiniteFourierTargetTrait k)
    (infiniteFourierProjection k) (infiniteFourierTargetTrait k) (infiniteKernelSourceChart k)
    (𝟙 _) (𝟙 _) (by rw [Category.comp_id, infiniteKernelSourceChart_comp_projection])
    (by rw [Category.comp_id, Category.id_comp])

theorem infiniteAffineChartMap_snd :
    infiniteAffineChartMap k ≫
        fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k) =
      pullback.snd (infiniteAffineProjection k) (infiniteFourierTargetTrait k) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem infiniteAffineChartMap_fst :
    infiniteAffineChartMap k ≫ pullback.fst _ _ =
      pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k) ≫
        infiniteKernelSourceChart k :=
  pullback.lift_fst _ _ _

/-- `X₁` is the preimage in `X` of `𝔸¹_{D'} ⊆ ℙ¹_{D'}`. -/
theorem isPullback_infiniteAffineChartMap :
    IsPullback (infiniteAffineChartMap k)
      (pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k))
      (pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (infiniteKernelSourceChart k) :=
  isPullback_pullbackMap_fst _ _ (infiniteKernelSourceChart_comp_projection k)

instance : IsOpenImmersion (infiniteAffineChartMap k) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_infiniteAffineChartMap k).flip inferInstance

/-- The special fibre of the strict chart of `X₁` is the open `A × s̄_∞'` of the special fibre of
the strict chart of `X`. -/
theorem infiniteFourierLisseSpecialOpen_top :
    infiniteFourierLisseSpecialOpen k ⊤ =
      (strictChartSpecialMap (endStrictRingHom k) (infiniteAffineChartMap k)
        (infiniteAffineChartMap_snd k)).opensRange := by
  have := isOpenImmersion_strictChartMap (endStrictRingHom k) (infiniteAffineChartMap k)
    (infiniteAffineChartMap_snd k)
  have e₁ := @opensRange_eq_preimage_of_isPullback _ _ _ _ _ _ _ _ this
    (isOpenImmersion_strictChartSpecialMap (endStrictRingHom k) (infiniteAffineChartMap k)
      (infiniteAffineChartMap_snd k))
    (isPullback_strictChartSpecialMap (endStrictRingHom k) (infiniteAffineChartMap k)
      (infiniteAffineChartMap_snd k)).flip
  have e₂ := opensRange_eq_preimage_of_isPullback
    (isPullback_strictChartMap (endStrictRingHom k) (infiniteAffineChartMap k)
      (infiniteAffineChartMap_snd k))
  have e₃ := opensRange_eq_preimage_of_isPullback (isPullback_infiniteAffineChartMap k)
  have e₄ := opensRange_eq_preimage_of_isPullback
    (affineTraceChart_isPullback (fourierDualCompletion k).hom).flip
  refine Eq.symm (e₁.trans ((congrArg (fun V ↦ (traitNearbyModel (endStrictRingHom k)
    (fourierTraitProjection (infiniteFourierProjection k)
      (infiniteFourierTargetTrait k))).i ⁻¹ᵁ V) (e₂.trans (congrArg (fun V ↦
        strictChartProjection (endStrictRingHom k) (fourierTraitProjection
          (infiniteFourierProjection k) (infiniteFourierTargetTrait k)) ⁻¹ᵁ V)
        (e₃.trans (congrArg (fun V ↦ pullback.fst (infiniteFourierProjection k)
          (infiniteFourierTargetTrait k) ⁻¹ᵁ V) e₄))))).trans ?_))
  have e₅ : ((⊤ : (fourierLine k).left.Opens).ι ≫ (fourierDualChart k).left).opensRange =
      (ProjectiveLine.affineChart (Spec (.of k))).opensRange := by
    rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Hom.image_top_eq_opensRange]
    rfl
  exact congrArg (fun V ↦ infiniteFourierSpecialToSource k ⁻¹ᵁ V) e₅.symm

end Langlands.Henniart.Laumon
