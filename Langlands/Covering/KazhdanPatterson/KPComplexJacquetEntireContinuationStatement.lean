import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement

/-!
# Entire continuation of the Jacquet integral of a flat family of `GL_r(ℂ)`

Jacquet's continuation theorem for the principal series of `GL_r(ℂ)`, in the conventions of the
module `KPComplexJacquetFunctionalEquationStatement`: for every flat family `F` (a section `s ↦ F s`
of the principal series of `(k, s)` whose restriction to `U(r)` does not depend on `s`), the
Jacquet integral `s ↦ kpComplexCoordinateJacquetIntegral (F s)`, defined at the dominant parameters
`s ∈ kpComplexDominantRegion r`, is the restriction of an entire function on `ℂ^r`.

Kazhdan and Patterson (§I.6, printed pp. 104–105) use a meromorphic continuation of this integral,
among the known results of H. Jacquet, *Fonctions de Whittaker associées aux groupes de Chevalley*,
Bull. Soc. Math. France 95 (1967), that they reformulate; the continuation stated here is entire.
H. Jacquet, *Archimedean Rankin–Selberg integrals* (2009), §3.3 (p. 17) and §7.2 (p. 47) of the
author-posted version, uses for `GL_n` the holomorphic continuation of the Jacquet integral to all
parameters on the smooth induced representation, citing N. Wallach, *Real Reductive Groups II*,
Theorem 15.4.1.

The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean

/-- **Entire continuation of the Jacquet integral in a flat family.** For every `r`, every
`k ∈ ℤ^r` and every flat family `F` for `k`, there is an entire function `c` on `ℂ^r` equal to
the Jacquet integral `kpComplexCoordinateJacquetIntegral (F s)` at every dominant `s`. -/
def KPComplexJacquetEntireContinuationStatement : Prop :=
  ∀ (r : ℕ) (k : Fin r → ℤ) (F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ),
    IsKPComplexFlatFamily k F →
      ∃ c : (Fin r → ℂ) → ℂ, Differentiable ℂ c ∧
        ∀ s ∈ kpComplexDominantRegion r, c s = kpComplexCoordinateJacquetIntegral (F s)

end Langlands.KazhdanPatterson
