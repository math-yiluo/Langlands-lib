import Langlands.Geometry.Perverse.AffineRealization
import WeilConjectures.WeilSheaf.FourierTraceAux

/-! # Transfer of compact support tests through an affine projection -/

noncomputable section

universe u

open AlgebraicGeometry AlgebraicGeometry.WeilComplex CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {ι : PadicAlgCl ℓ →+* ℂ} {w : ℝ}

local notation "D" => derivedLowerShriek k ℓ

section

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]

set_option maxHeartbeats 900000 in
/-- An affine étale test pulls back to another affine test along an affine map. -/
lemma onTestsAffineShriek (f : Y ⟶ X) [f.IsOver (Spec (.of k))] [IsAffineHom f] [LocallyOfFiniteType f]
    {K : WeilComplex k ℓ Y} (h : OnTests K 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w)) :
    OnTests (((D) f).obj K) 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w) := by
  intro U _ _ _ _ _ j _ _
  let V := pullback f j
  let a : V ⟶ Y := pullback.fst f j
  let b : V ⟶ U := pullback.snd f j
  have c : IsPullback a b f j := IsPullback.of_hasPullback _ _
  let : V.Over (Spec (.of k)) := ⟨b ≫ U ↘ Spec (.of k)⟩
  have : b.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : a.IsOver (Spec (.of k)) := ⟨by
    change a ≫ Y ↘ Spec (.of k) = b ≫ U ↘ Spec (.of k)
    rw [← comp_over f (Spec (.of k)), ← comp_over j (Spec (.of k)), ← Category.assoc, c.w, Category.assoc]⟩
  have : Etale a := MorphismProperty.of_isPullback c.flip inferInstance
  have : IsAffineHom b := MorphismProperty.of_isPullback c inferInstance
  have : LocallyOfFiniteType b := MorphismProperty.of_isPullback c inferInstance
  have : IsAffine V := isAffine_of_isAffineHom b
  have : LocallyOfFiniteType (V ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType (b ≫ U ↘ Spec (.of k)))
  have : QuasiCompact (V ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact (b ≫ U ↘ Spec (.of k)))
  have : IsSeparated (V ↘ Spec (.of k)) := inferInstanceAs (IsSeparated (b ≫ U ↘ Spec (.of k)))
  obtain ⟨e⟩ := nonempty_iso_derivedLowerShriek_upperStar (k₀ := k) (l := ℓ) f j b a c
  obtain ⟨r⟩ := nonempty_iso_derivedLowerShriek_comp (k₀ := k) (l := ℓ) b (U ↘ Spec (.of k))
  exact (h V a).of_iso ((homologySheaf 0).mapIso
    (r.app ((upperStar a).obj K) ≪≫ ((D) (U ↘ Spec (.of k))).mapIso (e.symm.app K)))

end

variable [Fact (ringChar k).Prime]

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1000000 in
/-- Relative Artin vanishing for the lower bound, by Verdier exchange. -/
lemma ge_affineShriek (f : Y ⟶ X) [IsAffineHom f.left]
    [LocallyOfFiniteType f.left] {K : Db ℓ Y.left} {n : ℤ} (h : ge ℓ Y.left n K) :
    ge ℓ X.left n ((boundedConstructibleLowerShriek ℓ f).obj K) := by
  have hs : PushStable ℓ f.left := boundedConstructible_rightDerivedLowerStar_obj ℓ f
  apply (middleDuality k ℓ X n _).2.2.mpr
  have hp := affineUpper k (.inl inferInstance) ℓ Fact.out _ _ X.hom f.left hs _
    (-n) ((middleDuality k ℓ Y n K).2.2.mp h)
  have hi := isIso_verdierExchange ℓ f K (dualizingComplex ℓ X)
  let e := ((boundedConstructibleHom ℓ Y).obj (Opposite.op K)).mapIso
    (upperShriekDualizingComplexIso ℓ f).symm
  let b := (boundedConstructibleLowerStar ℓ f).mapIso e ≪≫
    @asIso _ _ _ _ (verdierExchange ℓ f K (dualizingComplex ℓ X)) hi
  exact (le ℓ X.left (-n)).prop_of_iso b hp

set_option maxHeartbeats 1100000 in
/-- Apply the criterion on the base once the compact direct image is perverse. -/
lemma affineShriekBound (f : Y ⟶ X) [IsAffineHom f.left]
    [LocallyOfFiniteType f.left] (A : Heart ℓ Y.left)
    (hle : le ℓ X.left 0 ((boundedConstructibleLowerShriek ℓ f).obj A.obj))
    (hd : ∀ B : Heart ℓ X.left,
      letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
      DetectsUpper ι ((weilRealization k ℓ X).obj B.obj)) :
    letI : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
    letI : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
    letI : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    let K := (weilRealization k ℓ Y).obj A.obj
    WeilMixed ι K → OnTests K 0 (fun F ↦ F.IsMixedOfWeightsAtMost ι w) →
      (((D) f.left).obj K).IsMixedOfWeightsAtMost ι w := by
  rintro K ⟨v, hv⟩ hw
  have : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType Y.hom›
  have : QuasiCompact (Y.left ↘ Spec (.of k)) := ‹QuasiCompact Y.hom›
  have : IsSeparated (Y.left ↘ Spec (.of k)) := ‹IsSeparated Y.hom›
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let B : Heart ℓ X.left :=
    ⟨(boundedConstructibleLowerShriek ℓ f).obj A.obj, hle, ge_affineShriek f A.property.2⟩
  let e := (weilRealizationLowerShriekIso ℓ f (compactificationOverField f)).app A.obj
  apply IsMixedOfWeightsAtMost.of_iso e
  apply hd B ⟨v, (hv.derivedLowerShriek f.left).of_iso e.symm⟩ w
  intro U _ _ _ _ _ j _ _
  exact (onTestsAffineShriek f.left hw U j).of_iso ((homologySheaf 0).mapIso
    (((D) (U ↘ Spec (.of k))).mapIso ((upperStar j).mapIso e.symm)))

end Langlands.Geometry.Perverse.WeightAmplification
