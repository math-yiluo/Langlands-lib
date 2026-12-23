import Langlands.Geometry.Perverse.ArithmeticDirectBounds
import Langlands.Geometry.Perverse.ArithmeticMixedProof

/-! # Transport of the Weil weight inequalities to arithmetic complexes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

theorem arithmeticDirectBounds : ArithmeticDirectBoundsStatement.{u} := by
  intro k _ _ ℓ _ _ ι w X Y _ _ _ _ _ _ f _ _ _
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X.left ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (Y.left ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) f.left
  refine ⟨fun L hL ↦ ?_, fun K hK ↦ ?_, fun h K hK ↦ ?_⟩
  · exact WeilComplex.IsMixedOfWeightsAtMost.of_iso ((weilRealizationUpperStarIso ℓ f).symm.app L)
      ((finiteWeightDetection k ℓ ι _ _ f.left).1 _ w hL)
  · let c := compactificationOverField f
    exact WeilComplex.IsMixedOfWeightsAtMost.of_iso ((weilRealizationLowerShriekIso ℓ f c).symm.app K)
      (WeilComplex.IsMixedOfWeightsAtMost.derivedLowerShriek hK f.left)
  · obtain ⟨e⟩ := WeilComplex.nonempty_verdierDual_derivedLowerStar_iso f.left
      ((weilRealization k ℓ X).obj K)
    let d := (WeilComplex.verdierDual k ℓ Y.left).mapIso ((realizationPushIso f h).app K).op
    exact WeilComplex.IsMixedOfWeightsAtMost.of_iso (e.symm ≪≫ d)
      (WeilComplex.IsMixedOfWeightsAtMost.derivedLowerShriek hK f.left)

end Langlands.Geometry.Perverse
