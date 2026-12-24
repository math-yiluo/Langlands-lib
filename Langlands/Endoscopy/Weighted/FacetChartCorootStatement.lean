import Langlands.Endoscopy.Weighted.FacetChart

/-! # Coroots under the transport data of a realized chart: statement

When a chart realizes transport data, the weight of every tame operator also carries the
coroot of a root `a` to the coroot of `t.index τ a`. -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard

universe i x y r u

/-- For a chart `C` realizing transport data `t`, every tame operator `τ`, root `a ∈ R` and
character `χ`, the root pairing satisfies
`⟨t.weight τ χ, (t.index τ a)^∨⟩ = ⟨χ, a^∨⟩`. -/
def ChartCorootStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k}, C.Realizes t →
    ∀ (τ : TameOperator k) (a : R) (χ : D.X),
      D.datum.toLinearMap (t.weight τ χ) (D.datum.coroot (t.index τ a)) =
        D.datum.toLinearMap χ (D.datum.coroot a)

end Langlands.Endoscopy.Weighted.Facet
