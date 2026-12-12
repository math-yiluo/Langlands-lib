# The constant term as a smooth family of Schwartz functions on the Levi group

The module proves that the slices of the constant term of a Schwartz function form a family to
which the parametric regularity theorem `ParametricCompactCartanInvariantIntegralStatement` can
be applied on the Levi group, under the continuity statement `ConstantTermContinuityStatement`
(Wallach 1988, 7.2.1, Theorem (2), printed p. 231).

## Setting

`P = MAN` is a parabolic pair of `R : RealReductiveGroup 𝔸 G`, `L = P.leviGroup` its Levi group,
`d` and `dL` Iwasawa coordinates of `R` and `L`, and `μN` a Haar measure on the nilradical
subgroup `N`. For a Schwartz function `f` on `⁰G`, `φ_f = P.constantTerm μN (R.conjugationAverage f)`
is the constant term of the `K`-conjugation average of `f`, a function on the Levi slice. Its
slices form the family

`u_Y(m) = φ_f(m exp Y)`, for `m ∈ ⁰L` and `Y ∈ 𝔞₀ = P.splitZeroPart`,

with `m` and `exp Y` mapped into the Levi slice by `P.leviZeroToSlice` and `P.splitZeroExp`.

## Results

- `ParabolicPair.schwartzDerivativeSeminorm_lt_top_of_schwartzSpace`: a Schwartz function has
  finite seminorms for every weight `s`, negative ones included. The seminorm with weight `s` is at
  most the one with weight `max s 0` (`HarishChandraSchwartz.nu_mono`; the length function
  `cartanLength` is nonnegative), which is finite by the definition of `schwartzSpace`.
- `ParabolicPair.constantTerm_family_hypotheses`: under `ConstantTermContinuityStatement`, the
  family `Y ↦ u_Y` satisfies, verbatim, the three hypotheses of
  `ParametricCompactCartanInvariantIntegralStatement` for the group `L` and the parameter space
  `V = 𝔞₀`:
  - `(X, Y) ↦ u_Y(m exp X)` is smooth at `(0, Y)` for every `m ∈ ⁰L` and `Y`: clause (a) of the
    continuity statement;
  - every derivative `m ↦ D^k_Y u(m)(w)` lies in the Schwartz space of `L`: clause (b);
  - every Schwartz seminorm of `m ↦ D^k_Y u(m)(w)` is bounded uniformly in `Y`.

## Proof of the uniform bounds

Fix `k`, `w`, words `left`, `right` on `⁰L` and a weight `s`. Clause (c) of the continuity
statement for the weight `r = max s 0 ≥ 0` gives a constant `C` and finitely many seminorms
`p_i` of `⁰G` with

`(1 + σ(exp Y))^r · p_{left, right, r}(D^k_Y u(·)(w)) ≤ C ∑ᵢ p_i(f)` for every `Y`.

The right side is finite by the first result. The seminorm with weight `s` is at most the one with
weight `r`, and `(1 + σ(exp Y))^r ≥ 1` as `σ ≥ 0` and `r ≥ 0`. So the seminorm with weight `s` is
at most `C ∑ᵢ p_i(f)` for every `Y`, which is the bound, uniformly in `Y`.

Source: Wallach, *Real Reductive Groups I* (1988), 7.2.1, Theorem (2), printed p. 231, and
7.4.10, printed pp. 249–250 (source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`).
