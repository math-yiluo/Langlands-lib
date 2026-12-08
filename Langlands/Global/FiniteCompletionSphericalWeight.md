# Positive spherical weights at the finite completions of a number field

Let `v` be a finite place of a number field `F`, with completion `F_v`, ring of integers `𝒪_v` and absolute norm `q_v = N(v)`. Let `s ∈ ℝ^(m+1)`. This module defines a weight on `GL_(m+1)(F_v)` and proves the local, non-archimedean case of the Gindikin–Karpelevich convergence criterion for it. The proof reduces both to the positive spherical functions of `Langlands.GeneralLinear.PositiveSpherical`.

## Local structures

- The completion is given the valuative and topological data of `Langlands.Global.CompletionPadic`.
- `mem_integer_iff` identifies its valuation integers with `𝒪_v`.
- `mem_maximalCompact_iff` describes `GL_(m+1)(𝒪_v)` by the integrality of the entries of a matrix and of its inverse.
- `integralGL v m` is that subgroup and `mem_integralGL_iff` is its membership criterion.
- `norm_diag_eq_one_of_mem_integralGL` shows that the diagonal entries of an upper triangular element of `integralGL v m` have norm one.
- `uniformizer v` is a uniformizer. `absNorm v` is `q_v`, with `1 < q_v` (`one_lt_absNorm`) and `‖ϖ_v‖ = q_v⁻¹` (`norm_uniformizer`). `residueCardinality_eq_absNorm` identifies `q_v` with the residue cardinality used by the spherical functions.

## The finite weight

- `character v s` is the exponent character `λ ↦ q_v ^ (-∑_i s_i λ_i)`.
- `finiteWeight v s g` is the real value of the positive spherical function `PositiveSpherical.spherical` of `character v s`. It is nonnegative (`finiteWeight_nonneg`).
- `finiteWeight_upperTriangular_mul`: for `b` upper triangular and `k ∈ integralGL v m`, `finiteWeight v s (b k) = ∏_i ‖b_(i i)‖ ^ s_i`. The spherical function is right invariant under `integralGL v m` (`spherical_mul_integral`). Its value at `b` is the character at the Iwasawa exponent `λ` of `b` (`Langlands.GeneralLinear.Iwasawa.exponent`). `norm_diag_eq` gives `‖b_(i i)‖ = q_v ^ (-λ_i)`.

## Convergence

- `rootCondition`: if `s_i − s_j > j − i` for every pair `i < j` with `w j < w i`, then `character v s` satisfies the `RootCondition` of `PositiveSpherical` for `w`. The root value at such a pair `(i, j)` is `q_v ^ ((j − i) − (s_i − s_j)) < 1`.
- `integrable_finiteWeight`: under the same hypothesis, and for every additive Haar measure `μ` on `F_v`, the function `X ↦ finiteWeight v s (P_w⁻¹ n(X))` on `InversionRoot w → F_v` is integrable for the product measure `Measure.pi (fun _ => μ)`, with one copy of `μ` for each element of `InversionRoot w`. Here `InversionRoot w` is the set of pairs `i < j` with `w⁻¹ j < w⁻¹ i`, the positions of the matrix entries of `U ∩ w U⁻ w⁻¹`, and `n(X)` is the element of `U ∩ w U⁻ w⁻¹` with these coordinates `X` (`inversionCoordinates`). The pairs indexing the measure are those reversed by `w⁻¹`, while the hypothesis is imposed at the pairs reversed by `w`. The two sets agree when `w⁻¹ = w`, as for the longest element, but not in general. The proof is `PositiveSpherical.intertwining_spherical_lt_top`, the finiteness of the intertwining integral of the spherical function at `1`. Measurability comes from the continuity of the integrand (`continuous_intertwining_integrand`).
