import Langlands.Global.AdelicCanonicalProbabilityMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! # Continuous functions in the compact canonical adelic \(L^2\) -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace

set_option maxRecDepth 4096

namespace Langlands.Global.RestrictionSplitCentre

open NumberField Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)

local notation "X" => CanonicalQuotient F G
local notation "μ" => canonicalMeasure F G
local notation "Γ" => canonicalRationalSubgroup F G

variable [CompactSpace (CanonicalQuotient F G)]

/-- On a compact canonical quotient, continuous functions have canonical \(L^2\) classes. -/
def canonicalContinuousToL2 : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ :=
  letI : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  letI : IsFiniteMeasure μ := canonicalMeasure_isFiniteMeasure hG
  ContinuousMap.toLp 2 μ ℂ

theorem coeFn_canonicalContinuousToL2 (f : C(X, ℂ)) :
    canonicalContinuousToL2 hG f =ᵐ[μ] f := by
  letI : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  letI : IsFiniteMeasure μ := canonicalMeasure_isFiniteMeasure hG
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f

theorem canonicalContinuousToL2_injective :
    Function.Injective (canonicalContinuousToL2 hG) := by
  letI : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  letI : IsFiniteMeasure μ := canonicalMeasure_isFiniteMeasure hG
  letI : (μ).IsOpenPosMeasure := canonicalMeasure_isOpenPosMeasure F G centralSplitTorusCharacter hG
  exact ContinuousMap.toLp_injective μ

theorem canonicalContinuousToL2_norm_sq (f : C(X, ℂ)) :
    ‖canonicalContinuousToL2 hG f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  letI : BorelSpace X := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  letI : IsFiniteMeasure μ := canonicalMeasure_isFiniteMeasure hG
  change ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (ContinuousMap.toLp 2 μ ℂ f),
    ContinuousMap.inner_toLp μ f f]
  have hz (z : ℂ) : z * (starRingEnd ℂ) z = @RCLike.ofReal ℂ _ (‖z‖ ^ 2) := by
    rw [RCLike.ofReal_pow]
    exact RCLike.mul_conj z
  simp_rw [hz, integral_ofReal, RCLike.ofReal_re]

theorem canonicalContinuousToL2_rightTranslate (g : AdelicGroupPoints F G) (f : C(X, ℂ)) :
    canonicalContinuousToL2 hG (f.comp (LeftCosetSpace.rightTranslateHomeomorph Γ g)) =
      canonicalL2RightAction F G centralSplitTorusCharacter hG g (canonicalContinuousToL2 hG f) := by
  let hμ := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG g
  apply Lp.ext
  refine (coeFn_canonicalContinuousToL2 hG _).trans ?_
  refine ((coeFn_rationalQuotientL2RightTranslate F G μ
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) g
      (canonicalContinuousToL2 hG f)).trans ?_).symm
  exact hμ.quasiMeasurePreserving.ae_eq_comp (coeFn_canonicalContinuousToL2 hG f)

end Langlands.Global.RestrictionSplitCentre
