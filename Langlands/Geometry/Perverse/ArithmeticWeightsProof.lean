import Langlands.Geometry.Perverse.ArithmeticWeights
import Langlands.Geometry.Perverse.WeilWeightsProof
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperLowerShriek

/-! # Proper direct images and purity through Weil realization -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- Compare the two proper direct image functors through the identity
compactification on the source. -/
def realizationProperIso (f : X ⟶ Y) [IsProper f.left] (h : PushStable ℓ f.left) :
    letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
    letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
    letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
    push ℓ f.left h ⋙ weilRealization k ℓ Y ≅
      weilRealization k ℓ X ⋙ WeilComplex.derivedLowerStar f.left := by
  letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  exact Functor.isoWhiskerRight
      (boundedConstructibleLowerShriekOfCompactificationOfIsProperIso ℓ f).symm _ ≪≫
    weilRealizationLowerShriekIso ℓ f (.ofIsProper f.left) ≪≫
    Functor.isoWhiskerLeft _ (WeilComplex.derivedLowerShriekIsoDerivedLowerStar f.left)

theorem arithmeticWeights : ArithmeticWeightsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  constructor
  · intro ι w K n
    let e := (weilRealizationShiftIso ℓ X n).app K
    unfold ArithmeticPure
    rw [← weilPure_shift_iff (w := w) ((weilRealization k ℓ X).obj K) n]
    exact ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩
  intro Y _ _ _ f _
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  have h : PushStable ℓ f.left := boundedConstructible_rightDerivedLowerStar_obj ℓ f
  let e := realizationProperIso ℓ f h
  refine ⟨h, ⟨e⟩, fun ι w K hK ↦ ?_⟩
  exact (WeilPure.proper hK f.left).2.of_iso (e.symm.app K)

end Langlands.Geometry.Perverse
