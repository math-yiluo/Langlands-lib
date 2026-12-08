import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement

/-!
# Convergence and holomorphy of the intertwining integrals of `GL_r(ℂ)` (Kazhdan–Patterson Proposition I.6.1)

The first assertion of Proposition I.6.1 of Kazhdan and Patterson (printed p. 102), over `ℂ`, for
the smooth principal series of `GL_r(ℂ)` in the conventions of the module
`KPComplexJacquetFunctionalEquationStatement`: for the permutation matrix `w` of `σ` and every
`s` in `kpComplexIntertwiningRegion σ`,

* for every function `f` of the principal series of `(k, s)` and every `g`, the integrand
  `x ↦ f(w⁻¹ n(x) g)` of `kpComplexIntertwiningIntegral σ f g` is integrable for
  `kpComplexCoordinateMeasure`;
* `kpComplexIntertwiningIntegral σ f` lies in the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)`;
* for every flat family `F` and every `g`, the value `(I_w (F s))(g)` is a holomorphic function
  of `s` on `kpComplexIntertwiningRegion σ`.

The statement is not proved here.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear (InversionRoot inversionCoordinates)

/-- Proposition I.6.1 of Kazhdan and Patterson (printed p. 102), convergence and analyticity of the
intertwining integrals, for the principal series of `GL_r(ℂ)`. For every `r`, `k ∈ ℤ^r` and
permutation `σ` with permutation matrix `w`:

1. for every `s ∈ kpComplexIntertwiningRegion σ` and every `f` in the principal series of
   `(k, s)`, the integrand `x ↦ f(w⁻¹ n(x) g)` is integrable for every `g`, and
   `kpComplexIntertwiningIntegral σ f` lies in the principal series of `(k ∘ σ⁻¹, s ∘ σ⁻¹)`;
2. for every flat family `F` for `k` and every `g`, the function
   `s ↦ kpComplexIntertwiningIntegral σ (F s) g` is complex differentiable on
   `kpComplexIntertwiningRegion σ`. -/
def KPComplexIntertwiningConvergenceStatement : Prop :=
  ∀ (r : ℕ) (k : Fin r → ℤ) (σ : Equiv.Perm (Fin r)),
    (∀ s ∈ kpComplexIntertwiningRegion σ,
      ∀ f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s),
        (∀ g : Langlands.GeneralLinear r ℂ,
          Integrable (fun x => f ((GeneralLinear.permutation r ℂ σ)⁻¹ *
              ((inversionCoordinates (F := ℂ) σ).symm x).val * g))
            (kpComplexCoordinateMeasure (InversionRoot σ))) ∧
        kpComplexIntertwiningIntegral σ f ∈
          principalSeries ℂ r (kpComplexCharacterFamily (k ∘ σ.symm) (s ∘ σ.symm))) ∧
    ∀ F, IsKPComplexFlatFamily k F → ∀ g : Langlands.GeneralLinear r ℂ,
      DifferentiableOn ℂ (fun s => kpComplexIntertwiningIntegral σ (F s) g)
        (kpComplexIntertwiningRegion σ)

end Langlands.KazhdanPatterson
