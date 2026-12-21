import Langlands.Geometry.Perverse.ArithmeticMixed
import Langlands.Geometry.Perverse.MixedDualProof
import Langlands.Geometry.Perverse.ArithmeticExtensionsProof
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import WeilConjectures.WeilSheaf.SmoothPurityNativeDirectTraceCriterion

/-! # Geometric fibre comparison and stability of mixed arithmetic complexes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Langlands.Henniart.Laumon
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor ZeroObject

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    {ι : PadicAlgCl ℓ →+* ℂ}

instance ArithmeticMixed.triangulated : (ArithmeticMixed ι X).IsTriangulated := by
  obtain ⟨c, hc⟩ := weilRealization_triangulated ℓ X
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  let R := weilRealization k ℓ X
  refine { exists_zero := ⟨0, Limits.isZero_zero _, ?_⟩
           isStableUnderShiftBy := fun n ↦ ⟨fun K hK ↦ ?_⟩
           ext₂' := fun T hT a b ↦ ⟨T.obj₂, ?_, ⟨Iso.refl _⟩⟩ }
  · exact (WeilMixed ι).prop_of_isZero (R.map_isZero (Limits.isZero_zero _))
  · exact (WeilMixed ι).prop_of_iso ((R.commShiftIso n).symm.app K)
      ((WeilMixed ι).le_shift n _ hK)
  · exact (WeilMixed ι).ext_of_isTriangulatedClosed₂ _ (R.map_distinguished T hT) a b

instance ArithmeticMixed.retracts : (ArithmeticMixed ι X).IsStableUnderRetracts where
  of_retract h hK := by
    have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    exact (WeilMixed ι).prop_of_retract (h.map (weilRealization k ℓ X)) hK

variable (f : X ⟶ Y) [LocallyOfFiniteType f.left] [QuasiCompact f.left] [IsSeparated f.left]

/-- Ordinary direct image commutes with Weil realization by weakly étale
base change along the projection from the geometric fibre. -/
def realizationPushIso (h : PushStable ℓ f.left) :
    letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
    letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
    letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
    push ℓ f.left h ⋙ weilRealization k ℓ Y ≅
      weilRealization k ℓ X ⋙ WeilComplex.derivedLowerStar f.left := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  let hf := (WeilComplex.objectProperty k ℓ Y.left).fullyFaithfulι.comp
    (ProEtaleWeilSheaf.derivedEquivCondensed k ℓ Y.left).fullyFaithfulFunctor
  let eX := WeilComplex.finiteBaseNativeDescentComparison (k₀ := k) (l := ℓ) (X := X.left)
  let eY := WeilComplex.finiteBaseNativeDescentComparison (k₀ := k) (l := ℓ) (X := Y.left)
  let e := geometricFiberWeilRightDerivedLowerStarIso
    (upperStarWeilCompatible (Profinite.padicAlgClRingObj ℓ) f.left (Over.w f))
  let d := WeilComplex.directTraceCondensedComparison (k₀ := k) (l := ℓ) f.left
  apply (hf.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (push ℓ f.left h) eY ≪≫
    Functor.isoWhiskerLeft (ProEtale.boundedConstructible (coeff ℓ X.left)).ι e.symm ≪≫
    Functor.isoWhiskerRight eX.symm _ ≪≫
    Functor.isoWhiskerLeft (weilRealization k ℓ X) d.symm

theorem arithmeticMixed : ArithmeticMixedStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro Y _ _ _ f _ _ _
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  have h : PushStable ℓ f.left := boundedConstructible_rightDerivedLowerStar_obj ℓ f
  let e := realizationPushIso f h
  have hm := (mixedDual k ℓ ι X.left).2 Y.left f.left
  refine ⟨h, ⟨e⟩, fun L hL ↦ ?_, fun K hK ↦ ⟨?_, fun c ↦ ?_⟩⟩
  · exact (WeilMixed ι).prop_of_iso ((weilRealizationUpperStarIso ℓ f).symm.app L)
      (hm.2 _ hL).1
  · exact (WeilMixed ι).prop_of_iso (e.symm.app K) (hm.1 _ hK).2
  · exact (WeilMixed ι).prop_of_iso ((weilRealizationLowerShriekIso ℓ f c).symm.app K)
      (hm.1 _ hK).1

section

variable (f : Y ⟶ X) [LocallyOfFiniteType f.left] [QuasiCompact f.left] [IsSeparated f.left]

lemma ArithmeticMixed.pull {K : Db ℓ X.left} (hK : ArithmeticMixed ι X K) :
    ArithmeticMixed ι Y ((pull ℓ f.left).obj K) := by
  obtain ⟨_, _, h, _⟩ := (arithmeticMixed k ℓ ι Y).2.2 X f
  exact h _ hK

lemma ArithmeticMixed.push (r : PushStable ℓ f.left) {K : Db ℓ Y.left}
    (hK : ArithmeticMixed ι Y K) : ArithmeticMixed ι X ((push ℓ f.left r).obj K) := by
  obtain ⟨_, _, _, h⟩ := (arithmeticMixed k ℓ ι Y).2.2 X f
  exact (h _ hK).1

end

end Langlands.Geometry.Perverse
