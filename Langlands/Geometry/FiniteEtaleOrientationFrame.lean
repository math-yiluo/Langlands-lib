import WeilConjectures.EtaleCohomology.Purity.Smooth.DiagonalOrientationCoefficientsFrame
import WeilConjectures.EtaleCohomology.Purity.Smooth.ThomFramesFundamentalClass
import WeilConjectures.SixFunctors.Etale.Derived.SupportsCounit

/-! # The codimension-zero class on an open and closed immersion -/

noncomputable section

universe u

namespace Langlands.Geometry.FiniteEtaleOrientation

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

private theorem isIso_zeroLocusSubschemeι_zero (f : Fin 0 → Γ(Z, ⊤)) :
    IsIso (Z.zeroLocusSubschemeι (Set.range f)) := by
  rw [Set.range_eq_empty f, zeroLocusSubschemeι,
    Scheme.isIso_subschemeι_iff_eq_bot, Ideal.span_empty]
  ext U
  simp

/-- An open immersion frames its own support by the empty tuple of equations. -/
def openImmersionZeroFrame [IsOpenImmersion i] : i.EtaleFrame 0 where
  U := Z
  e := i
  etale := inferInstance
  f := Fin.elim0
  toZ := Z.zeroLocusSubschemeι (Set.range Fin.elim0)
  isPullback :=
    have := isIso_zeroLocusSubschemeι_zero (Z := Z) (Fin.elim0 : Fin 0 → Γ(Z, ⊤))
    IsPullback.of_horiz_isIso_mono ⟨rfl⟩

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
  [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ] [HasInvertibleExponent Λ X]

set_option quotPrecheck false in
local notation "T0[" Y "]" => (tateObject Λ Y ((0 : ℕ) : ℤ))⟦2 * ((0 : ℕ) : ℤ)⟧
set_option quotPrecheck false in
local notation "unitToTwistZero[" Y "]" =>
  (HasTateTwist.twistObjectZeroIso (Λ := Λ) Y).inv ≫
    (shiftFunctorZero' _ (2 * (0 : ℤ)) (by simp)).inv.app _

omit [HasKummerClass.IsNormalized Λ] in
private theorem frameClass_zero_comp_counit (F : i.EtaleFrame 0) :
    frameClass Λ F ≫ (rightDerivedUpperShriekAdjunction Λ
      (F.U.zeroLocusSubschemeι (Set.range F.f))).counit.app (T0[F.U]) =
      unitToTwistZero[F.U] := by
  rw [frameClass, kummerBoundaryProduct]
  exact liftCounitOfRangeEqUniv_comp_counit Λ _ _ _

/-- The codimension-zero fundamental class restricts to the unit on its open support. -/
def ThomFundamentalClassZeroRestrictionStatement [IsOpenImmersion i] [IsClosedImmersion i]
    (hT : HasThomFrames Λ 0 i) (hR : HasRegularZariskiFrames 0 i)
    {k : Type u} [Field k] (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX] : Prop :=
    letI : HasInvertibleExponent Λ Z := HasInvertibleExponent.of_hom i
    (leftDerivedUpperStarConstantComplexIso Λ i).inv ≫
      (L((i)^*[ModuleCat.{u + 1} Λ])).map
        (thomFundamentalClass Λ hT hR aX ≫
          (rightDerivedUpperShriekAdjunction Λ i).counit.app (T0[X])) ≫
      (leftDerivedUpperStarTateShiftIso Λ i ((0 : ℕ) : ℤ)).hom =
      unitToTwistZero[Z]

set_option maxHeartbeats 650000 in
/-- The restriction to the empty frame computes the codimension-zero class. -/
theorem thomFundamentalClass_zero_restrict_to_support [IsOpenImmersion i] [IsClosedImmersion i]
    (hT : HasThomFrames Λ 0 i) (hR : HasRegularZariskiFrames 0 i)
    {k : Type u} [Field k] (aX : X ⟶ Spec (.of k)) [LocallyOfFiniteType aX] :
    ThomFundamentalClassZeroRestrictionStatement i Λ hT hR aX := by
  unfold ThomFundamentalClassZeroRestrictionStatement
  let F := openImmersionZeroFrame i
  have hr := frameRestriction_thomFundamentalClass Λ hT hR aX F
  have hc := congrArg (· ≫ (rightDerivedUpperShriekAdjunction Λ
    (F.U.zeroLocusSubschemeι (Set.range F.f))).counit.app (T0[F.U])) hr
  rw [frameClass_zero_comp_counit, frameRestriction] at hc
  erw [restrictSupportedClass_comp_counit (Λ := Λ) F.e i _ F.toZ F.isPullback _ _ _] at hc
  exact hc

end Langlands.Geometry.FiniteEtaleOrientation
