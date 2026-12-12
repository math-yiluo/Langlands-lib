# The constant-family case of the parametric invariant integral

The theorem `Langlands.RealReductive.compactCartanInvariantIntegral_of_parametric` proves
`CompactCartanInvariantIntegralOfParametricStatement`: the parametric regularity theorem
`ParametricCompactCartanInvariantIntegralStatement` for the invariant integral on a compact
Cartan subgroup implies its single-function form `CompactCartanInvariantIntegralStatement`
(Wallach 1988, Theorem 7.4.6, printed p. 247), with the same seminorm bounds.

## Auxiliary results

In the namespace `Langlands.RealReductive.RealReductiveGroup`:

- `iteratedFDeriv_const_family`: for a constant family `a ↦ f` on a normed space `V`, the
  function `g ↦ D^k_a u(g)(w)` is `f` if `k = 0` and `0` otherwise (`iteratedFDeriv_zero_apply`,
  `iteratedFDeriv_const_of_ne`).
- `schwartzSpace_zero`: the zero function is a Schwartz function (it lies in
  `schwartzSubmodule`).
- `invariantIntegral_zero`: the invariant integral of the zero function vanishes. The orbit
  integrand `centralizingOrbitFunction` of `0` is `0` at every point of the quotient, in both cases
  of its definition, so the orbital integral and `F_0` vanish.

## The proof

Fix the data of `CompactCartanInvariantIntegralStatement` and take the three clauses of the
parametric statement for them. The parameter space is the one-point space `PUnit`, and the
family of a Schwartz function `f` is the constant family `u_a = f`. Its hypotheses hold:

- joint smoothness: `(X, a) ↦ f(g exp X)` is the smooth map `X ↦ f(g exp X)` (the first part of
  `schwartzSpace`) composed with the first projection;
- Schwartz derivatives: by `iteratedFDeriv_const_family` they are `f` or `0`;
- locally uniform bounds: the derivatives do not depend on the parameter, and their seminorms are
  finite. A seminorm with a negative weight `s` is at most the one with weight `max s 0`
  (`HarishChandraSchwartz.nu_mono`, as the length function `cartanLength` is nonnegative), which
  is finite for a Schwartz function.

Clauses (i) and (iii): the function `E` of the parametric clause gives `x ↦ E(x, ·)` at the point
of `PUnit`. Joint smoothness at `(0, ·)` composed with `Y ↦ (Y, ·)` gives `IsRhoCoverSmoothOn`,
and the derivative identity for `k = 0` gives `E = F_f` on the regular set.

Clause (ii): take the constant `C` and the seminorms of the parametric clause (ii) for the same
word and weight. Given `f` and a function `E` as in clause (i) of the single-function form, the
function `(x, a) ↦ E(x)` satisfies the hypotheses of the parametric clause (ii). Joint smoothness
is `IsRhoCoverSmoothOn` composed with the first projection. The derivative identity holds for
`k = 0` by the agreement of `E` with `F_f`, and for `k > 0` both sides vanish, by
`iteratedFDeriv_const_of_ne` and `invariantIntegral_zero`. The bound of the parametric clause
for `k = 0` is the bound of clause (ii), with the same `C` and seminorms.

Source: Wallach, *Real Reductive Groups I* (1988), Theorem 7.4.6, printed p. 247 (source
`wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`).
