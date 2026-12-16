import Langlands.GroupScheme.IntegralModel
import Langlands.AlgebraicGeometry.PointTopology.AffineBoundedness
import Langlands.LocalField.LaurentSeries
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The finite type Néron property and bounded integral points

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.8, printed p. 48.
-/

set_option autoImplicit false
noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.IntegralModel

section Property

variable {R F : Type u} [CommRing R] [IsDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F]
  {T : GroupScheme (Spec (CommRingCat.of F))}

/-- A smooth model terminal for the specified generic identification among smooth
finite type group schemes. The source need not be affine or have connected fibres. -/
def IsFiniteTypeNeron (M : IntegralModel R F T) : Prop :=
  M.IsSmooth ∧
  ∀ (H : GroupScheme (Spec (CommRingCat.of R))), Smooth H.X.hom → QuasiCompact H.X.hom →
    ∀ e : (GroupScheme.baseChange (Spec.algebraMap R F)).obj H ≅ T,
      ∃! f : H ⟶ M.group,
        (GroupScheme.baseChange (Spec.algebraMap R F)).map f ≫ M.genericIso.hom = e.hom

end Property

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- Integral sections give the greatest algebraically bounded subgroup for
the actual `t`-adic valuation, without a local compactness hypothesis. -/
def HasGreatestBoundedPoints {k : Type u} [Field k]
    {T : GroupScheme (Spec (CommRingCat.of (LaurentSeries k)))} [IsAffine T.X.left]
    (M : IntegralModel (PowerSeries k) (LaurentSeries k) T) : Prop :=
  IsGreatest {H : Subgroup (rationalPoints T) |
    IsAlgebraicallyBounded (LaurentSeries k) T.X (H : Set (rationalPoints T))} M.integralPoints

/-- The greatest bounded subgroup criterion on a geometric disc and uniqueness of
the finite type Néron model up to unique isomorphism with the given generic fibre. -/
def FiniteTypeNeronOfBoundedStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (T : GroupScheme (Spec (CommRingCat.of (LaurentSeries k)))) [IsAffine T.X.left]
    (M : IntegralModel (PowerSeries k) (LaurentSeries k) T),
    M.IsSmooth → M.HasGreatestBoundedPoints →
    M.IsFiniteTypeNeron ∧ Function.Injective M.integralPointMap ∧
    ∀ N : IntegralModel (PowerSeries k) (LaurentSeries k) T, N.IsFiniteTypeNeron →
      ∃! e : N.group ≅ M.group,
        (GroupScheme.baseChange (Spec.algebraMap (PowerSeries k) (LaurentSeries k))).map e.hom ≫
          M.genericIso.hom = N.genericIso.hom

end Langlands.GroupScheme.IntegralModel
