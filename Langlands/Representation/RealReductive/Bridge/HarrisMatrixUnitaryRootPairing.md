# The root pairing of the diagonal compact Cartan subalgebra of `U(n - 1, 1)`

Module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryRootPairing`,
namespace `Langlands.RealReductive`.

Let `R₀ = (clozelNoncompactUnitary n).zeroReductive (clozelNoncompactUnitary_isInnerType n)`,
with ambient algebra `𝕄 = Unit → Matrix (Fin n) (Fin n) ℂ`, and let `𝔱 = harrisDiagonalCartan n`
be its diagonal compact Cartan subalgebra. Its elements are the `diag(i t)` with `t ∈ ℝⁿ`
(module `Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryCompactCartan`). The
module `Langlands.Representation.RealReductive.HarishChandraParameter` defines the root pairing
`rootPairing 𝔱 λ α = Im λ(H_α)` through coroot vectors `H_α ∈ 𝔱`, characterized by
`-traceForm(H_α, X) = Im α(X)` for `X ∈ 𝔱`. Here `traceForm X Y = Tr_ℝ(L_{XY})` is the trace
of left multiplication on `𝕄` (module `Langlands.Representation.RealReductive.Parabolic`). This
module computes these notions in diagonal coordinates. It also computes the set
`positiveRootsOfForm 𝔱 λ` of roots pairing positively with a form (module
`Langlands.Representation.RealReductive.DiscreteSeriesParameter`), its compact part, and the half
sums `rho`. For the diagonal form of `w` this set is a positive system when `j ↦ Re w_j` is
injective; for the form `0` it is empty. The results are the usual formulas for `𝔲(p, q)`, up to the positive normalizing
constant `κ` of the trace form. Notation: `harrisDiagonalForm n w` is the form
`X ↦ Σ_a w_a X_aa` on `𝔱`, and `harrisDiagonalRoot n a b` is `e_a - e_b`.

## The trace form on `𝔱`

- `harrisTraceLinear n : 𝕄 →ₗ[ℝ] ℝ`, `M ↦ Tr_ℝ(L_M)` (`harrisTraceLinear_apply`). By
  definition, `traceForm X Y = harrisTraceLinear n (X Y)` (`traceForm_eq_harrisTraceLinear`).
- `harrisMatrixUnit n a b`: the matrix unit `E_ab` of `𝕄`.
- `harrisTraceLinear_unit_eq n a b`: the diagonal matrix units all have the same trace. Indeed,
  `E_aa = E_ab E_ba` and `E_bb = E_ba E_ab` (`Matrix.single_mul_single_same`). Also
  `L_{XY} = L_X L_Y` (`LinearMap.mulLeft_mul`) and `Tr(fg) = Tr(gf)`
  (`LinearMap.trace_mul_comm`).
- `harrisTraceConstant n` (written `κ`): `Tr_ℝ(L_1) / n`. `harrisTraceLinear_unit n a` says that
  every `E_aa` has trace `κ`: the `E_aa` sum to `1` (`Matrix.sum_single_one`) and have equal
  traces.
- `harrisTraceConstant_pos n hn`: `κ > 0` for `n > 0`. `Tr_ℝ(L_1)` is the real dimension of `𝕄`
  (`LinearMap.trace_one`), which is positive because `𝕄` is nontrivial.
- `harrisTraceLinear_diagonal n r`: for `r ∈ ℝⁿ`, the real diagonal matrix `diag(r)` has trace
  `κ Σ_j r_j`, because `diag(r) = Σ_j r_j E_jj`.
- `traceForm_harrisDiagonalElement n s t`: **`traceForm(diag(i s), diag(i t)) = -κ Σ_j s_j t_j`**.
  The product is the real diagonal matrix `diag(-s_j t_j)`.

## Coroot vectors and the pairing

- `harrisCorootVector n w`: the element `diag(i Re w / κ)` of `𝔱`.
- `isCorootVector_harrisDiagonalForm n hn w`: for `n > 0` it is a coroot vector of the diagonal
  form of `w`. For `X = diag(i t)`, both `-traceForm(diag(i Re w / κ), X)` and
  `Im Σ_j w_j i t_j` equal `Σ_j Re w_j t_j`.
- `eq_harrisCorootVector_of_isCorootVector n hn hH`: it is the only coroot vector. If
  `H = diag(i h)` is one, then `κ Σ_j h_j t_j = κ Σ_j (Re w_j / κ) t_j` for all `t`. Taking
  `t = e_j` gives `h_j = Re w_j / κ`.
- `corootVector_harrisDiagonalForm n hn w`: hence `corootVector 𝔱 (harrisDiagonalForm n w)` is
  `harrisCorootVector n w`.
- `rootPairing_harrisDiagonalForm n hn w' w`: **`⟨w', w⟩ = (Σ_j Re w'_j Re w_j) / κ`**, since
  `Im Σ_j w'_j i (Re w_j / κ) = Σ_j Re w'_j Re w_j / κ`.
- `rootPairing_harrisDiagonalRoot n w a b`: **`⟨w, e_a - e_b⟩ = (Re w_a - Re w_b) / κ`**. Here
  `n > 0` because `Fin n` has the element `a`.

## Roots pairing positively, regularity and half sums

- `mem_positiveRootsOfForm_harrisDiagonalForm n w α`: **the roots pairing positively with the
  diagonal form of `w` are the `e_a - e_b` with `Re w_b < Re w_a`**. The roots are the
  `e_a - e_b` with `a ≠ b` (`isRoot_harrisDiagonalCartan_iff`). The pairing
  `(Re w_a - Re w_b) / κ` is positive exactly when `Re w_b < Re w_a`, because `κ > 0`. The strict
  inequality forces `a ≠ b`. When `j ↦ Re w_j` is injective, `diag(i Re w)` is a regular element
  of `𝔱` (no root vanishes on it), and these roots form the positive system it defines. For
  `w = 0` the set is empty.
- `isRegularParameter_harrisDiagonalForm_iff n w`: the diagonal form of `w` is a regular
  parameter (`IsRegularParameter`: nonzero pairing with every root) exactly when
  `j ↦ Re w_j` is injective.
- `injOn_harrisDiagonalRoot n`: `(a, b) ↦ e_a - e_b` is injective on the pairs with `a ≠ b`
  (`harrisDiagonalRoot_inj`).
- `rho_image_harrisDiagonalRoot n S hS`: **for a finite set `S` of pairs `(a, b)` with `a ≠ b`,
  `ρ` of the set `{e_a - e_b | (a, b) ∈ S}` is the diagonal form of
  `½ Σ_{(a, b) ∈ S} (e_a - e_b)`**. The `finsum` over the image is the sum over `S`
  (`finsum_mem_image`, by the previous item), and `harrisDiagonalForm n` is linear.
- `positiveRootsOfForm_harrisDiagonalForm n w`: the set `Δ` of roots pairing positively with the
  diagonal form of `w` is the image of the finite set of pairs `{(a, b) | Re w_b < Re w_a}`.
- `compactPositiveRoots_harrisDiagonalForm n w`: the set `{α ∈ Δ | IsCompactRoot 𝔱 α}` of
  positive compact roots of `w` is the image of the pairs with `Re w_b < Re w_a` and
  `E_ab = harrisRootVector () a b` in the compact Lie algebra
  (`isCompactRoot_harrisDiagonalRoot_iff`).
- `harrisDiagonalForm_injective n`: distinct coefficient vectors give distinct forms. The value
  at `diag(i e_r)` is `i w_r`.

## References

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, Chapter IX (roots, positive systems and `ρ` for a compact
  Cartan subalgebra; the Harish-Chandra parameter and its positive system).
