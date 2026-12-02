import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CoverCompletionField
import Langlands.Correspondence.Laumon.PlaceCompletionDatumComparison
import Langlands.ClassFieldTheory.Local.LocalFieldIntegerExtension
import Langlands.LocalFactor.Ramification.Herbrand.GeneralFinite
import WeilConjectures.AlgebraicGeometry.NormalizationCover
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# The local invariants of a finite cover of curves at a point, computed in the completion

Let `f : Y → X` be a finite morphism of smooth integral curves over a finite field with
separable extension of function fields, `τ : K(Y)^sep ≃ K(X)^sep` a ring isomorphism restricting
to the identity of `K(X)`, `x` a closed point of `X` with a completion choice `cx`, whose datum
identifies the completion of `K(X)` at the place of `cx` with `F = κ((t))`, and
`s ∈ Gal(K(X)^sep/K(X))`. Suppose that the valuation `a ↦ v_x(s (τ a))` of `K(Y)^sep` has the
valuation ring of a completion choice `c` at a closed point `y` of `Y` above `x`. Then the
field `E = F(ι(s(τ(K(Y)))))` (`pointCoverCompletionField`) is the completion of `K(Y)` at `y`
(Serre, *Local Fields*, II §3, Theorem 1 and its Corollary 1, printed pp. 30–31), and its
invariants over `F`, for its canonical local-field structure
(`Langlands.Ramification.Local.localTopologicalData`), are those of `f` at `y`:

* the ramification index `e(E/F)` is the ramification index `e_y` of `f` at `y`
  (Serre, II §3, Theorem 1 (ii));
* the residue degree `f(E/F)` satisfies `f(E/F) · [κ(x) : k] = [κ(y) : k]`, the residue field
  of `E` being `κ(y)` over the residue field `κ(x)` of `F` (Serre, II §3, Theorem 1 (ii));
* the different of the integers of `E` over those of `F` is the power `δ_y` of the maximal
  ideal, where `δ_y = curveDifferentExponent f y` is the exponent at `y` of the different of the
  semilocal ring of `Y` over the local ring of `X` at `x` (Serre, III §4, Proposition 10, printed
  p. 52: the different is preserved by completion).

`CoverCompletionInvariantsStatement` states these three identities.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing ValuativeRel
open scoped Langlands.ClassFieldTheory.Local

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option synthInstance.maxHeartbeats 400000 in
/-- **The local invariants of a finite cover at a point.** For a finite morphism `f : Y → X` of
smooth integral curves over a finite field `k` with separable extension of function fields, an
isomorphism `τ : K(Y)^sep ≃ K(X)^sep` restricting to the identity of `K(X)`, a closed point `x`
of `X` with a completion choice `cx` (residue field `κ`), `s ∈ Gal(K(X)^sep/K(X))`, a closed
point `y` of `Y` above `x` and a completion choice `c` at `y` such that `a ↦ v_x(s (τ a))` and
the valuation of `c` have the same valuation ring on `K(Y)^sep`: the field
`E = pointCoverCompletionField cx τ s`, finite over `F = κ((t))` and with its local-field
structure `localTopologicalData F E`, has ramification index `e_y`, residue degree `f` with
`f · [κ(x) : k] = [κ(y) : k]`, and different `𝔪_E ^ δ_y` over the integers of `F`, where
`δ_y = curveDifferentExponent f y`. -/
def CoverCompletionInvariantsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    haveI : FiniteDimensional X.left.functionField Y.left.functionField :=
      f.left.finiteDimensional_functionField hgen
    ∀ (τ : SeparableClosure Y.left.functionField ≃+* SeparableClosure X.left.functionField)
      (hτ : ∀ a : X.left.functionField,
        τ (algebraMap Y.left.functionField (SeparableClosure Y.left.functionField)
            (algebraMap X.left.functionField Y.left.functionField a)) =
          algebraMap X.left.functionField (SeparableClosure X.left.functionField) a)
      (x : X.left.finitePoints) (cx : PointCompletionChoice X.left x.1)
      (s : Gal(SeparableClosure X.left.functionField/X.left.functionField))
      (y : Y.left.finitePoints), f.left y.1 = x.1 →
      ∀ c : PointCompletionChoice Y.left y.1,
        (∀ a : SeparableClosure Y.left.functionField,
          cx.datum.sepValuation (s (τ a)) ≤ 1 ↔ c.datum.sepValuation a ≤ 1) →
        haveI := finiteDimensional_pointCoverCompletionField cx τ hτ s
        letI S := Langlands.Ramification.Local.localTopologicalData
          (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)
        letI := S.topology
        letI := S.valuativeRel
        letI := S.valuativeExtension
        letI := S.localField
        (ClassFieldTheory.Local.localRamificationFactor (LaurentSeries cx.datum.κ)
            (pointCoverCompletionField cx τ s) : ℤ) = f.left.ramificationIndex y.1 ∧
          ClassFieldTheory.Local.localResidueDegree (LaurentSeries cx.datum.κ)
              (pointCoverCompletionField cx τ s) * X.hom.degreeOver x.1 =
            Y.hom.degreeOver y.1 ∧
          differentIdeal (𝒪[LaurentSeries cx.datum.κ]) S.Integers =
            maximalIdeal S.Integers ^ curveDifferentExponent f.left y.1

end Langlands.Henniart.Laumon
