import Langlands.Endoscopy.Weighted.FacetIwahoriHecke
import Langlands.Endoscopy.Weighted.FacetModelPieces

/-! # Geometric Lie bounds for charts anisotropic modulo the center -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.AlgebraicGeometry GroupScheme Nonstandard

universe i x y r u

/-- If the chart torus contains a maximal split torus and all roots vanish on
invariant directions, every rational point preserves the geometric Lie
filtration at every position, regardless of its valuation height. -/
def AnisotropicChartBoundsStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {I : Set D.I} {W : Words I} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy W → C.Realizes t → C.MaxApartment → t.minimalRoots = R →
    ∀ v, t.Position v → ∀ (g : rationalPoints C.G) d X,
      C.splitBound v d (C.geometricAdjoint g X) ↔ C.splitBound v d X

end Langlands.Endoscopy.Weighted.Facet
