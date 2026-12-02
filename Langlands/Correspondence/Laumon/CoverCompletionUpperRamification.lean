import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CoverCompletionField
import Langlands.Correspondence.Laumon.PlaceCompletionDatumComparison
import Langlands.LocalFactor.Ramification.Herbrand.GeneralFinite

/-!
# The upper ramification groups at a point of a finite cover, computed in the completion of the base

Let `f : Y → X` be a finite morphism of smooth integral curves over a finite field with
separable extension of function fields, `τ : K(Y)^sep ≃ K(X)^sep` a ring isomorphism restricting
to the identity of `K(X)`, `x` a closed point of `X` with a completion choice `cx`, whose datum
identifies the completion of `K(X)` at the place of `cx` with `F = κ((t))`, and
`s ∈ Gal(K(X)^sep/K(X))`. Suppose that the valuation `a ↦ v_x(s (τ a))` of `K(Y)^sep` has the
valuation ring of a completion choice `c` at a closed point `y` of `Y`. The field
`E = F(ι(s(τ(K(Y)))))` (`pointCoverCompletionField`) is then a completion of `K(Y)` at `y`, and
the homomorphism `σ ↦ τ⁻¹ s⁻¹ φ(σ) s τ` (`pointCoverCompletionHom`) identifies its absolute
Galois group with the decomposition group of the place of `c` (Serre, *Local Fields*, II §3,
Theorem 1 and Corollary 4, printed pp. 30–31).

The completion datum of `c` gives a second completion of `K(Y)` at the same place, the Laurent
series field `κ_y((t))`, whose absolute Galois group the datum identifies with the same
decomposition group. Two completions of a valued field are isomorphic as valued fields, and the
upper ramification filtration of a local field is defined by its valuation alone (Serre, IV §3,
printed pp. 73–76). So the two identifications carry the upper ramification groups `G^v` of `E`
(for its canonical local-field structure `Langlands.Ramification.Local.localTopologicalData`)
and of `κ_y((t))` onto the same subgroups of `Gal(K(Y)^sep/K(Y))`.
`CoverCompletionUpperRamificationStatement` states this for `v > 0`, the indices on which the
Swan conductors depend.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ValuativeRel

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option synthInstance.maxHeartbeats 400000 in
/-- **The upper ramification groups at a point of a cover, through the completion of the base.**
For a finite morphism `f : Y → X` of smooth integral curves over a finite field `k` with
separable extension of function fields, an isomorphism `τ : K(Y)^sep ≃ K(X)^sep` restricting to
the identity of `K(X)`, a closed point `x` of `X` with a completion choice `cx`,
`s ∈ Gal(K(X)^sep/K(X))`, a closed point `y` of `Y` above `x` and a completion choice `c` at `y`
such that `a ↦ v_x(s (τ a))` and the valuation of `c` have the same valuation ring on
`K(Y)^sep`: for every `v > 0`, the image of the upper ramification group `G^v` of the field
`E = pointCoverCompletionField cx τ s` (with its local-field structure `localTopologicalData`)
under `pointCoverCompletionHom cx τ s` equals the image of the upper ramification group `G^v` of
`κ_c((t))` under the isomorphism `φ` of the datum of `c` followed by the inclusion of the
decomposition group in `Gal(K(Y)^sep/K(Y))`. -/
def CoverCompletionUpperRamificationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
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
        ∀ v : ℝ, 0 < v →
          (Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
              (pointCoverCompletionField cx τ s) (SeparableClosure (LaurentSeries cx.datum.κ))
              v).map (pointCoverCompletionHom cx τ s) =
            (Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
              (LaurentSeries c.datum.κ) (SeparableClosure (LaurentSeries c.datum.κ)) v).map
              ((AlgEquiv.restrictScalarsHom Y.left.functionField).comp
                c.datum.φ.toMulEquiv.toMonoidHom)

end Langlands.Henniart.Laumon
