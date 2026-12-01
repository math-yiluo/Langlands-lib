import Langlands.AbelianScheme.PicardOpenSubgroup
import Langlands.AbelianScheme.SemistableCurve
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! # `Pic⁰` of a semistable curve over a DVR as an open subgroup of the Picard functor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- **Deligne's theorem on `Pic⁰` of a semistable curve, over a discrete valuation ring**
(Bosch, Lütkebohmert and Raynaud, *Néron models*, §9.4, Theorem 1). Let `V` be a discrete
valuation ring and `x : X ⟶ Spec V` a semistable curve (`IsSemistableCurve x`). Then the
identity component `Pic⁰_{X/V}` of the relative Picard functor is an open subgroup of
`Pic_{X/V}` (`AlgebraicGeometry.picardFunctor x`) represented by a commutative group scheme
`G` over `V` whose structure morphism is smooth, separated, quasi-compact and geometrically
connected: there are `G` and a morphism `φ` from the functor of points of `G` to `Pic_{X/V}`
with `IsPicardOpenSubgroup x G.toGrp φ`. -/
def SemistablePicardZeroOpenSubgroupStatement : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (X : Scheme.{u}) (x : X ⟶ Spec (.of V)), IsSemistableCurve x →
      ∃ (G : CommGroupScheme (Spec (.of V)))
        (φ : (Langlands.AlgebraicGeometry.AlgebraicSpace.schemeYoneda (Spec (.of V))).obj G.X ⟶
          (picardFunctor x).obj),
        Smooth G.X.hom ∧ IsSeparated G.X.hom ∧ QuasiCompact G.X.hom ∧
          GeometricallyConnected G.X.hom ∧ IsPicardOpenSubgroup x G.toGrp φ

end Langlands.AbelianScheme
