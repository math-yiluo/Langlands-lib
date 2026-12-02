import Langlands.Correspondence.Laumon.NearbyCycles
import WeilConjectures.AlgebraicGeometry.Local.LocalAcyclicityAbelianSheaf
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.Derived
import WeilConjectures.SixFunctors.ProEtale.Comparison.Defs

/-!
# Local acyclicity and the vanishing of nearby cycles on the strict charts

Let `f : X ⟶ Spec A` be a chart over the strict target trait `S^nr` (through `ι`), with strict
chart `X^nr` and special fibre `X^nr_s̄`. For an étale sheaf `G` of modules over a finite ring `T`
in which the characteristic of `k` is invertible, let `B` be the corresponding complex of
`T̲`-module objects on `X_proét` (the image of `ν^* G` under the finite-coefficient
equivalence). This file states that the nearby cycles `Ψ(B)` vanish on an open `V` of the special
fibre when, at every geometric point of `V`, the stalk of `G` is zero and the structure map
`X^nr ⟶ S^nr` is locally acyclic relative to the pullback of `G` (weil-conjectures'
`AlgebraicGeometry.Etale.IsLocallyAcyclicAtRelative`).

The stalk of `Ψ(B)` at a geometric point `x` of the special fibre is the cohomology of the
strict-local geometric generic fibre `X^nr_(x) ×_{S^nr} η̄` (SGA 7 XIII, (2.1.3) and Proposition
(2.1.4), p. 100; in the Library `Langlands.Henniart.Laumon.strictNearbyStalkFormula`). Local
acyclicity at `x` relative to a sheaf with zero stalk makes this cohomology vanish, for the
geometric point `η̄` of `S^nr`, up to the purely inseparable extension to an algebraic closure,
which does not change étale cohomology.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- **Local acyclicity kills the nearby cycles** (finite coefficients). Let `T` be a finite
discrete ring in which the characteristic of the finite field `k` is invertible, `f : X ⟶ Spec A`
a chart with `ι : A →+* R^nr`, `G` an étale sheaf of `T`-modules on `X` and `B` the complex of
`T̲`-module objects on `X_proét` corresponding to `G` in degree `0`. Let `V` be an open of the
special fibre `X^nr_s̄`. If at every geometric point `x` of `V` the stalk of `G` is zero and
`X^nr ⟶ S^nr` is locally acyclic relative to the pullback of `G` at `x`, then the restriction to
`V` of the nearby cycles `Ψ(B)` is zero. -/
def LocallyAcyclicNearbyVanishingStatement : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
    [Finite T] (k : Type u) [Field k] [Finite k], IsUnit (ringChar k : T) →
    ∀ (A : Type u) [CommRing A] (ι : A →+* endStrictRing k) (X : Scheme.{u})
      (f : X ⟶ Spec (.of A))
      (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} T)))
      (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj (Profinite.continuousMapRingObj T) X))),
      Nonempty ((finiteCoefficientDerivedEquivalence X T).functor.obj B ≅
        (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) X).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor _ 0).obj G)) →
      ∀ (V : (strictChartSpecial ι f).Opens),
        (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ V),
          IsZero ((Scheme.pointSmallEtale (strictChartPoint ι f (x ≫ V.ι) ≫
            strictChartProjection ι f)).sheafFiber.obj G) ∧
          Etale.IsLocallyAcyclicAtRelative (strictChartStructure ι f)
            (strictChartPoint ι f (x ≫ V.ι))
            ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T))
              AddCommGrpCat.{u + 1})).obj
              ((Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T))
                (strictChartProjection ι f)).obj G))) →
        IsZero (L((V.ι)^*⟦Profinite.continuousMapRingObj T⟧).obj
          (chartNearbyCycles (Profinite.continuousMapRingObj T) ι f B))

end Langlands.Henniart.Laumon
