# Traces over a finite orthogonal sum of subrepresentations

Module `Langlands.Representation.RealReductive.OrthogonalSumTrace`.

## Statement

`hasTraceOn_orthogonalSum`: let `π` be a Hilbert representation of a topological group `G`,
let `σ i`, for `i : Fin n`, be Hilbert representations of `G`, and let
`e i : σ_i →ₗᵢ[ℂ] π` be linear isometries such that

- each `e i` intertwines, `e i (σ_i(g) x) = π(g) (e i x)`;
- the ranges are pairwise orthogonal, `⟪e i x, e j y⟫ = 0` for `i ≠ j`;
- the ranges span the whole space, `⨆ i, range (e i) = ⊤`.

Let `H` be a subgroup of `G` with a Borel measurable structure, `μ` a measure on `H` and
`f : G → ℂ`. Suppose that `π` has trace `c` on `(H, μ, f)` (`HasTraceOn`, module
`Langlands.Representation.RealReductive.IntegratedOperator`). That is, there is a trace-class
operator `T` with trace `c` such that for every vector `x` the orbit `h ↦ f(h) π(h) x` is
Bochner integrable on `H` for `μ` and `T x = ∫_H f(h) π(h) x dμ(h)`, the integral taken
vector by vector. Then there are numbers `t i` such that each `σ_i` has trace `t i` on
`(H, μ, f)` and `∑ i, t i = c`.

This is the additivity of the trace over a finite orthogonal decomposition into closed
invariant subspaces. It is used for the trace identities of a basic representation with
imaginary exponent, which is a finite orthogonal sum of irreducible tempered
representations. Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de
Lie réductifs II*, Ann. Sci. ÉNS 23 (1990), give this finite decomposition in §2.1, equation
(2.1), printed p. 199, and its analogue for limits of discrete series in §2.2, Remark 3,
printed p. 201.

## Proof

Write `W i` for the range of `e i`, a closed subspace isometric to `σ_i` through
`ε i = LinearIsometry.equivRange (e i)`. The orthogonality and spanning hypotheses make the
family `W i` an internal Hilbert sum (`IsHilbertSum.mkInternal`; a finite sum of subspaces
that equals `⊤` is in particular dense).

Let `T` be the trace-class operator realizing `π(f)`. The Hilbert-sum trace theorem
`hilbertSumTrace` (module `Langlands.Analysis.HilbertSumTraceProof`) applied to `T` gives that
each compression `C i = P_i ∘ T ∘ ι_i` (orthogonal projection onto `W i` after `T` after the
inclusion) is trace class, and that `∑ i, trace (C i) = trace T` as a sum over the finite
index set (`hasSum_fintype`).

For each `i`, set `t i = trace (C i)`. The operator realizing `σ_i(f)` is the conjugate
`ε_i⁻¹ ∘ C i ∘ ε_i` (`isometryConj`), trace class with the same trace
(`isTraceClass_isometryConj`, `operatorTrace_isometryConj`). To identify it with the weak
integral, let `L = ε_i⁻¹ ∘ P_i : π → σ_i`, a continuous linear map with `L (e i y) = y`. By the
intertwining property,
`f(h) σ_i(h) x = L (f(h) π(h) (e i x))`, so the integrand for `σ_i` is the image under `L` of
the integrand for `π` at the vector `e i x`. Integrability and the integral pass through the
continuous linear map `L` (`ContinuousLinearMap.integrable_comp`,
`ContinuousLinearMap.integral_comp_comm`), and the value
`L (T (e i x)) = ε_i⁻¹ (P_i (T (ι_i (ε_i x))))` is the conjugated compression applied to `x`.
