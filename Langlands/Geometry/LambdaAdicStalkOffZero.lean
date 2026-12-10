import Langlands.Geometry.LambdaAdicComparisonInputs
import Langlands.Geometry.LambdaAdicRealizationDegreeZero
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.KProjective
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralLisseDerivedAux
import WeilConjectures.TraceFormula.PointFiberFunctor

/-!
# Derived stalks of the λ-adic realization

`stalkOffZeroStatement` proves `StalkOffZeroStatement`. The derived stalks of the realization
of a lisse reduction system at a geometric point vanish outside degree zero.

The realization is a module placed in degree zero (`ambientRealizationIsoSingle`), and derived
pullback to the point keeps it in degree zero (`leftDerivedUpperStarSingleFunctorIso`). Over a
separably closed field the unit module is projective
(`ProEtale.CondensedRing.projective_tensorUnit_pointMod`). So maps from the unit in degree zero
to a module in degree zero shifted by a nonzero integer vanish
(`DerivedCategory.subsingleton_singleFunctor_hom_shift`).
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
noncomputable local instance (priority := 30000) stalkOffZeroDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1}
      (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

/-- The derived stalk of an ambient realization at a geometric point vanishes outside degree
zero. -/
theorem isZero_gradedHom_leftDerivedUpperStar_ambient (X : Scheme.{u}) {k : Type u} [Field k]
    [IsSepClosed k] [Fact (ringChar k ≠ ℓ)] (x : Spec (.of k) ⟶ X) (i : ℤ) (hi : i ≠ 0)
    (M : ℕᵒᵖ ⥤ ModuleSheaf X 𝒪) :
    IsZero ((gradedHom ℓ k (-i)).obj
      ((upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor.obj
        ((ambientRealization P X).obj M))) := by
  refine isZero_gradedHom_of_subsingleton k (-i) _ ?_
  let e := (upperStar (Profinite.padicAlgClRingObj ℓ) x).leftDerivedFunctor.mapIso
      (ambientRealizationIsoSingle P X M) ≪≫
    leftDerivedUpperStarSingleFunctorIso (Profinite.padicAlgClRingObj ℓ) x _ 0
  have := DerivedCategory.subsingleton_singleFunctor_hom_shift (𝟙_ (PointMod ℓ k))
    ((upperStar (Profinite.padicAlgClRingObj ℓ) x).obj
      ((Mod.extendScalars (rationalizationMap P X)).obj ((integralLimit P X).obj M)))
    (b := -(-i)) (by omega)
  exact @Equiv.subsingleton _ _ ((Iso.refl _).homCongr ((shiftFunctor _ (-(-i))).mapIso e)) this

/-- The derived stalks of the realization of a lisse system at geometric points vanish outside
degree zero, in the setting of `LambdaAdicComparisonStatement`. -/
theorem stalkOffZeroStatement : StalkOffZeroStatement.{u} := by
  intro k _ _ Ω _ _ _ 𝒪 _ _ _ _ _ _ K _ _ _ ℓ _ _ hℓ P h X Ω' _ _ _ x i hi S
  exact isZero_gradedHom_leftDerivedUpperStar_ambient P X.base.left x i hi S.obj

end Langlands.Geometry.LambdaAdicRealization
