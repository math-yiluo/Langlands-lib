import Langlands.Endoscopy.Weighted.FacetIwahoriHecke

/-! # The image of rational character heights in a tame chart -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u

/-- The heights realized by rational points are the pairings of fixed classes
in the inertia coinvariants of the algebraic fundamental group. -/
def ChartHeightImageStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k}, C.Realizes t →
    ∀ l : ToralPoint D ℚ, t.RationalDirection l → (∀ a : R, l (D.datum.root a) = 0) →
    let relations := AddSubgroup.closure (D.datum.coroot' '' R ∪
      {x | ∃ (μ₀ : D.X →ₗ[ℤ] ℤ) (τ : TameOperator k), τ.gamma = 1 ∧
        x = μ₀.comp (t.weight τ).toLinearMap - μ₀})
    (∃ g : rationalPoints C.G, ∀ χ, valuationHeight C.G g χ =
      (l (LeviHeight.restrict C.p C.L χ) : ℝ)) ↔
    ∃ μ₀ : D.X →ₗ[ℤ] ℤ,
      (∀ τ, μ₀.comp (t.weight τ).toLinearMap - μ₀ ∈ relations) ∧
      ∀ χ, (∀ τ, t.weight τ χ = χ) → (∀ a ∈ R, D.datum.coroot' a χ = 0) →
        l χ = (μ₀ χ : ℚ)

end Langlands.Endoscopy.Weighted.Facet
