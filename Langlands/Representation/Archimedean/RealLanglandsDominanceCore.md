# Comparison of the exponents of two presentations of a constituent

The module `Langlands.Representation.Archimedean.RealLanglandsDominanceCore` compares the
real block exponents of two real standard modules that both reach the same irreducible
`(𝔤, K)`-module `V`: `V` is a subquotient of a `(𝔤, K)`-stable subspace `W` of the
`O(N)`-finite standard module `X(ds)` (through a subquotient map `q : W → V`), and a quotient
of the standard module `X(es)` (through a nonzero intertwiner `p : X(es) → V`). Everything is
in the namespace `Langlands.Archimedean.RealLanglandsDominance`. The results are derived: the
argument compares the growth of matrix coefficients along central scalings of standard Levi
subgroups, in the spirit of the asymptotic proof of the Langlands quotient theorem (the
exponents of a constituent are bounded by the leading exponents of the module containing it).

## Setting

`es = flat dss` is cut into classes `dss : Fin c → List RealBlock` of sizes
`sz = RealLeviSlices.sz dss`, `N = ∑ sz i`, such that the real block exponent is constant on
each class (`heq`) and strictly decreases from a class to a later one (`hlt`); these are the
tie classes of `exists_tieClasses` (in `RealTieClasses`), possibly with empty classes. For a
position `p < N`, `cls sz p` is its class, `t^ds p = realPositionBlockExponent ds p` and
`t^es p = realPositionBlockExponent es p`; `d_s = scaleGL sz s = diag(s^{cls p})` is the central
scaling and `scaleExponent sz t = ∑_p cls(p) (−t_p + (N − 1)/2 − p)` is the exponent of
`RealLanglandsDominanceAsymptotics`.

## Results

- `const_of_tieClasses`: the position block exponents of `flat dss` are constant on the
  classes.
- `sz_pos`: nonempty classes have positive size.
- `exists_lower_transfer` (lower bound through `es`): if `V` is irreducible, `q` is a
  `(𝔤, K)`-subquotient map from `W` and `p ≠ 0` is a real standard intertwiner from `X(es)`,
  there are an `O(N)`-finite function `u` of the dual principal series of `ds`, `w ∈ W` and
  `ε > 0` with `ε (m+1)^{scaleExponent sz t^es} ≤ |∫_{O(N)} u(κ d_{m+1}) w(κ) dκ|` for all large
  `m`.
- `weighted_le` (the weighted inequality): if moreover `realRank ds = N` and `t^ds` is
  nonincreasing on the positions `< N`, then `∑_{p<N} cls(p) (t^ds p − t^es p) ≤ 0`.
- `not_forall_eq` (strictness): if `ds = flat dssD` is cut into tie classes of the same sizes
  `sz` and `W ≠ ⊤`, then `t^es l ≠ t^ds l` for some `l < N`.
- `sum_blockExponent_eq` (equal totals): if `realRank ds = realRank es = n`, then
  `∑_{l<n} t^es l = ∑_{l<n} t^ds l`.
- `weighted_le_of_eq`, `not_forall_eq_of_eq`: the same two statements for modules of rank `n`
  with a proof of `∑ sz i = n`, so that they apply to every cut of `es` into classes of total
  size `n`; in `weighted_le_of_eq` the monotonicity of `t^ds` is stated on natural numbers
  `p ≤ q < n`.

The analytic results use the Library theorems `realLeviChartIntegrable`,
`realLeviParabolicIntegration` and `realTemperedStandardIrreducible` and so carry no extra
hypotheses.

## Proofs

`const_of_tieClasses` locates both positions in their classes (`exists_mem_flat`); `sz_pos`
uses that every real block has positive rank.

`exists_lower_transfer`. The block exponents of `es` are nonincreasing and strictly decrease
between classes (`anti_of_tieClasses`, `strict_of_tieClasses`), and the class standard modules
are irreducible (`irreducible_cl` with `realTemperedStandardIrreducible`). Write `cl_i` for the
twisted class lists of `RealLeviSlices`. `realLeviWitness` gives `O(sz_i)`-finite functions
`φ_i` of the principal series of the inverse position characters of `cl_i` and `h₀ ∈ X(es)`
such that the limit pairing `Θ(z, h₀)` is nonzero for every `O(N)`-finite function `z` of the
dual principal series of `es` satisfying the following product identity. For every choice of
mode lists `Js_i` (one integer mode per induction slot of `cl_i`) that are jointly allowed,
meaning that the mode `j` at each induction slot of weight `M` satisfies `|j| ≥ M`, and every
block diagonal element `diag(κ_0, …, κ_{c−1})` with `κ_i ∈ O(sz_i)`, the iterated block
Fourier coefficient of `z` at `diag(κ_0, …, κ_{c−1})` along the induction slots of `es`, with
the concatenated modes `Js_0 ++ ⋯ ++ Js_{c−1}`, equals the product over `i` of the coefficients
of `φ_i` at `κ_i` along the induction slots of `cl_i` with the modes `Js_i`. The identity is
required only for jointly allowed modes and only at these block diagonal elements of the
compact group. `ker p` is a proper `(𝔤, K)`-stable subspace
(`IsRealStandardIntertwiner.isGKSubmodule_ker`, and `ker p ≠ ⊤` as `p ≠ 0`). Applied to the
`φ_i` and `ker p`, `realLeviDensity` gives `z` in the `O(N)`-finite dual principal series of
`es` with `∫_{O(N)} z x = 0` for all `x ∈ ker p`, and its conclusion is exactly the product
identity above for jointly allowed modes at block diagonal elements of compact blocks. So the
witness applies to `z`, and `Θ(z, h₀) ≠ 0`. As `p` is surjective
(`IsRealStandardIntertwiner.surjective`), `exists_transfer` (in
`RealLanglandsDominanceTransfer`) produces `u` and `w ∈ W` with the same matrix coefficients as
`z` and `h₀` at every `g`. The lower bound `exists_lower` of the matrix coefficient of `z, h₀`
along `d_{m+1}` is `ε |c(m+1)|`, and `|c(m+1)| = (m+1)^{scaleExponent sz t^es}` by
`norm_scaleChar` and `scaleExponent_re_flat` (the real parts of the position exponents may be
replaced by the block exponents in `scaleExponent`).

`weighted_le`. For every `δ > 0`, `exists_upper_ds` (in `RealLanglandsDominanceBound`) bounds
the same matrix coefficient by `B (m+1)^{scaleExponent sz (t^ds − δ ·)}`. Comparing with the lower
bound by `le_of_eventually_rpow` and expanding by `scaleExponent_sub` gives
`scaleExponent sz t^es ≤ scaleExponent sz t^ds + δ S` with `S = ∑_p cls(p) p ≥ 0`; letting
`δ → 0` (`le_of_forall_pos_le_add` with `δ = e/(S+1)`) gives
`scaleExponent sz t^es ≤ scaleExponent sz t^ds`, and the difference of the two sides is
`−∑_p cls(p) (t^ds p − t^es p)`.

`not_forall_eq`. Suppose `t^es l = t^ds l` for all `l < N`, and take `u`, `w`, `ε` from
`exists_lower_transfer`. Since `ds = flat dssD` satisfies the exponent conditions and its class
modules are irreducible, `RealReverseInduced.theta_eq_zero_of_mem` gives `Θ(u, w) = 0` for the
proper subspace `W`. By `tendsto_scaled`, `c(m+1)⁻¹ M(m+1) → K Θ(u, w) = 0`, where `c` is the
scaling character of `ds`, so eventually `|M(m+1)| < ε |c(m+1)|`. But
`|c(m+1)| = (m+1)^{scaleExponent sz t^ds} = (m+1)^{scaleExponent sz t^es}` by the assumption,
against the lower bound `ε (m+1)^{scaleExponent sz t^es} ≤ |M(m+1)|`.

`sum_blockExponent_eq`. The identity matrix of `𝔤𝔩_n` acts on `X(xs)` by the scalar
`realStandardCentralExponent n xs`, the sum of the position exponents
(`realStandardLie_identity`). Choosing `v ≠ 0` in `V`, `v = p x` and `p x = q w`, the action on
`v` is computed through `p` (from `X(es)`) and through `q` (from `W ⊆ X(ds)`), so the two
scalars agree. Their real parts are the sums of the block exponents, because the deviations
`expDev` of the real parts of the position exponents from the block exponents sum to zero
(`sum_expDev_eq_zero`).

`weighted_le_of_eq` and `not_forall_eq_of_eq` substitute `n = ∑ sz i`.
