import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Seminorm bound for the continued Jacquet integral of `GL_r(ℂ)`

The continuation of the Jacquet integral of a compact-finite flat family of the principal series
of `GL_r(ℂ)` is bounded, locally uniformly in the parameter, by finitely many derivative
seminorms of the family's restriction to `U(r)`. The conventions are those of the module
`KPComplexJacquetFunctionalEquationStatement`: characters `kpComplexCharacterFamily k s`, flat
families `IsKPComplexFlatFamily`, the coordinate Jacquet integral
`kpComplexCoordinateJacquetIntegral` and its region of convergence `kpComplexDominantRegion r`.
The derivatives are the iterated right derivatives `iteratedRightDerivative ℂ D` along words `D`
of skew-Hermitian matrices, that is, along the Lie algebra of `U(r)`.

The bound is the local form of the continuity of the Jacquet integral on the smooth principal
series in its compact picture: H. Jacquet, *Archimedean Rankin–Selberg integrals* (2009), §3.3
(p. 17) and §7.2 (p. 47) of the author-posted version, citing N. Wallach, *Real Reductive
Groups II*, Theorem 15.4.1.

The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open scoped Matrix

/-- **Seminorm bound for the continued Jacquet integral.** For every `r`, every `k ∈ ℤ^r` and
every compact set `C` of parameters there are a finite set `S` of words of skew-Hermitian
matrices and a constant `M` with the following property. Let `F` be a flat family for `k` whose
members are `U(r)`-finite, and let `c` be an entire function on `ℂ^r` equal to the Jacquet
integral of `F s` at every dominant `s`. If the derivatives of `F 0` along the words of `S` are
bounded by `B` on `U(r)`, then `‖c s‖ ≤ M * B` for every `s ∈ C`. -/
def KPComplexJacquetContinuationSeminormBoundStatement : Prop :=
  ∀ (r : ℕ) (k : Fin r → ℤ) (C : Set (Fin r → ℂ)), IsCompact C →
    ∃ (S : Finset (List (Matrix (Fin r) (Fin r) ℂ))) (M : ℝ),
      (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
      ∀ F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ, IsKPComplexFlatFamily k F →
        (∀ s, F s ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s))
          (unitaryCompact ℂ r)) →
        ∀ c : (Fin r → ℂ) → ℂ, Differentiable ℂ c →
          (∀ s ∈ kpComplexDominantRegion r, c s = kpComplexCoordinateJacquetIntegral (F s)) →
          ∀ B : ℝ, (∀ D ∈ S, ∀ κ ∈ unitaryCompact ℂ r,
              ‖NormalizedIntertwining.Archimedean.iteratedRightDerivative ℂ D (F 0) κ‖ ≤ B) →
            ∀ s ∈ C, ‖c s‖ ≤ M * B

end Langlands.KazhdanPatterson
