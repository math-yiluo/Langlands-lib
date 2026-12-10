import Langlands.Geometry.LambdaAdicComparisonInputs
import Langlands.Geometry.LambdaAdicRealizationDegreeZero
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.LeftTExact
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.KProjective
import WeilConjectures.TraceFormula.PointFiberFunctor

/-!
# Compactly supported cohomology of the λ-adic realization in negative degrees

`cohomologyNegativeStatement` proves `CohomologyNegativeStatement`. The compactly supported
pro-étale cohomology of the realization of a lisse reduction system vanishes in negative
degrees.

On bounded constructible complexes the derived lower shriek to the point is the restriction of
`Rf_!(c)`, for a compactification `c` given by Nagata's theorem
(`boundedConstructibleLowerShriekCompatibility`). This is the exact extension by zero along the
open immersion of `c`, followed by the total right derived pushforward along its proper leg.
The realization is a module placed in degree zero (`ambientRealizationIsoSingle`). Extension
by zero keeps it in degree zero, and a total right derived functor creates no homology below
the lowest degree of its input (`Functor.isGE_rightDerivedFunctor_obj`). The unit of the point
is projective, so maps from it into a shift of a complex are computed by homology
(`DerivedCategory.subsingleton_singleFunctor_hom_shift_iff_of_projective`). Properness of the
scheme is not used.
-/

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleFrobeniusCorrespondenceLefschetz
open EtaleInverseImage EtaleTorsorTrace Langlands.Shimura.Coefficients

-- The same small-hom localization as in `LambdaAdicRealization`.
noncomputable local instance (priority := 30000) cohomologyNegativeDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

/-- The compactly supported cohomology over a separably closed field of a module placed in
degree zero vanishes in negative degrees. -/
theorem isZero_gradedHom_lowerShriek_single {k : Type u} [Field k] [IsSepClosed k]
    [Fact (ringChar k ≠ ℓ)] {Z : Scheme.{u}} {f : Z ⟶ (point k).left} (c : Compactification f)
    (G : Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (rationalRing ℓ Z)) (i : ℤ)
    (hi : i < 0) :
    IsZero ((gradedHom ℓ k (-i)).obj ((rightDerivedLowerShriekOfCompactification
      (Profinite.padicAlgClRingObj ℓ) c).obj ((DerivedCategory.singleFunctor _ 0).obj G))) := by
  refine isZero_gradedHom_of_subsingleton k (-i) _ ?_
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let K := (lowerStar Λ c.g).rightDerivedFunctor.obj
    ((DerivedCategory.singleFunctor _ 0).obj ((openImmersionLowerShriek Λ c.i).obj G))
  let e : (rightDerivedLowerShriekOfCompactification Λ c).obj
      ((DerivedCategory.singleFunctor _ 0).obj G) ≅ K :=
    (lowerStar Λ c.g).rightDerivedFunctor.mapIso
      (((openImmersionLowerShriek Λ c.i).mapDerivedCategorySingleFunctor 0).app G)
  have hK : K.IsGE 0 := Functor.isGE_rightDerivedFunctor_obj _ _ 0
  have hH : IsZero ((DerivedCategory.homologyFunctor _ (-(-i))).obj K) :=
    DerivedCategory.isZero_of_isGE K 0 (-(-i)) (by omega)
  have : Subsingleton ((DerivedCategory.singleFunctor _ 0).obj (𝟙_ (PointMod ℓ k)) ⟶
      (shiftFunctor _ (-(-i))).obj K) :=
    (DerivedCategory.subsingleton_singleFunctor_hom_shift_iff_of_projective _ K _).2
      ⟨fun a b ↦ hH.eq_of_tgt a b⟩
  exact @Equiv.subsingleton _ _ ((Iso.refl _).homCongr ((shiftFunctor _ (-(-i))).mapIso e)) this

/-- The compactly supported cohomology of a realization vanishes in negative degrees. -/
theorem isZero_proEtaleCohomology_realization {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)] [IsLocalRing 𝒪] (X : SeparatedFiniteType Ω)
    (h : ∀ S : LisseSystems 𝒪 X.base.left, ProEtale.boundedConstructible
      (rationalRing ℓ X.base.left) ((ambientRealization P X.base.left).obj S.obj))
    (S : LisseSystems 𝒪 X.base.left) (i : ℤ) (hi : i < 0) :
    IsZero ((proEtaleCohomology ℓ X i).obj ((realizationFunctor P X.base.left h).obj S)) := by
  have := HasCompactification.of_over (toPoint X.base)
  let e := (boundedConstructibleLowerShriekCompatibility ℓ (toPoint X.base)).app
      ((realizationFunctor P X.base.left h).obj S) ≪≫
    (rightDerivedLowerShriek (Profinite.padicAlgClRingObj ℓ) (toPoint X.base).left).mapIso
      (ambientRealizationIsoSingle P X.base.left S.obj)
  exact (isZero_gradedHom_lowerShriek_single (HasCompactification.compactification _) _ i
    hi).of_iso ((gradedHom ℓ Ω (-i)).mapIso e)

/-- The compactly supported pro-étale cohomology of the realization of a lisse system on a
proper scheme vanishes in negative degrees, in the setting of
`LambdaAdicComparisonStatement`. -/
theorem cohomologyNegativeStatement : CohomologyNegativeStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ _ hℓ P h X _ S i hi
  have : Fact (ringChar Ω).Prime :=
    ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
  have : Fact (ringChar Ω ≠ ℓ) := ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  exact isZero_proEtaleCohomology_realization P X (h X) S i hi

end Langlands.Geometry.LambdaAdicRealization
