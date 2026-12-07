import Langlands.Correspondence.Laumon.VanishingBaseLineCoefficient
import Langlands.Correspondence.Laumon.VanishingBaseLineTwistClause
import Langlands.Correspondence.Laumon.VanishingBaseLineTrivialization
import Langlands.Correspondence.Laumon.ChartConeCoefficientLaws
import Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleProof
import Langlands.Correspondence.Laumon.NearbyBaseLineTwistLemmas

/-!
# Twists of vanishing cycles by complexes from the base: the system on every chart

Proof of `VanishingBaseLineSystemStatement`: the maps of vanishing cycles transported from the
functorial cones of specialization of the strict chart, with the coefficient comparisons
`chartConeCoefficient`, and the twists `vanishingBaseLineTwist` form a system of twists of
vanishing cycles.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **Twists of vanishing cycles by complexes from the base** (SGA 7 XIII (2.1.1)–(2.1.2),
Laumon (2.5.2)). On every chart over the end trait of a finite field, the maps on the chosen
vanishing cycles transported from the functorial cones of specialization of the strict chart,
with the coefficient comparisons `chartConeCoefficient`, are functorial, equivariant and
compatible with the coefficient changes, and the twists `vanishingBaseLineTwist` form a system of
twists of vanishing cycles for them. -/
theorem vanishingBaseLineSystem : VanishingBaseLineSystemStatement.{u} := by
  intro k _ _ X f
  let h := strictTraitGenericPointsWeaklyEtale.{u}
  let C := chartConeSystem (ι := endStrictRingHom k) f h
    (fun a _ K => chartConeCoefficient f h a K)
  refine ⟨C.toMaps, C.toMaps_isFunctorial,
    C.toMaps_isEquivariant (chartConeSystem_isEquivariant f h _),
    C.toMaps_isCoefficientCompatible (chartConeSystem_isCoefficientCompatible f h),
    fun Λ _ _ W₀ B => vanishingBaseLineTwist f Λ h W₀ B, ?_, ?_⟩
  · intro Λ _ _ W₀ hW₀
    exact ⟨isDualizable_strictBaseLine f Λ hW₀, fun B =>
      ⟨isVanishingBaseLineTwist_chart f Λ h W₀ _ (isDualizable_strictBaseLine f Λ hW₀) B,
        isVanishingBaseLineTrivialization_chart f Λ h W₀ _ B⟩⟩
  · intro Λ Λ' _ _ _ _ a _ W₀ hW₀ B
    exact isVanishingBaseLineTwistCoefficient_chart f a W₀ h
      (isDualizable_strictBaseLine f Λ hW₀)
      (isDualizable_strictBaseLine f Λ' (isDualizable_baseLineCoefficientChange a hW₀)) B

end Langlands.Henniart.Laumon
