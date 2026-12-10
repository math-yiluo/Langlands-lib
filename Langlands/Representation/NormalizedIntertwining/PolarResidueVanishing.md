# Residues along a polar hyperplane vanish at points of holomorphy

Module `Langlands.Representation.NormalizedIntertwining.PolarResidueVanishing`.

A rational family `P` (`RationalFamily`, module `Basic`) presents an operator family by a
regular denominator `P.den` and a numerator `P.num`, with value `P.value t = P.den(t)⁻¹ P.num t`.
The statements on residues of normalized intertwining operators in this Library, such as
`DiscretePairSimplePoleStatement` and `SpehDiscretePairSimplePoleStatement`, present
`a · N(σ, π, ·)` for a polar factor `a` by a family `Q` cleared against a normalized
presentation `P₀`: `P₀.den · Q.num = Q.den · a · P₀.num`. This module proves that `Q.num`, hence
the value of `Q`, vanishes at every zero `s` of `a` at which `N(σ, π, ·)` is holomorphic; this
holds for every `Q` satisfying the cleared relation. For distinct indices `i ≠ j` and the polar
factor `1 − q^{(s_i − s_j) − (t_i − t_j)}` of the hyperplane `t_i − t_j = s_i − s_j`, if `Q` is
moreover regular at `s` (as in those statements), then `Q(s)` is `log q` times the residue of
`N(σ, π, ·)` in the transverse coordinate `(t_i − t_j) − (s_i − s_j)`, so the residue vanishes at
points of holomorphy. (Without regularity of `Q` at `s` the value `Q(s)` carries no residue
information: the cleared relation survives multiplying `Q.num` and `Q.den` by a common regular
factor vanishing at `s`, and `RationalFamily.value` is then `0` there by convention.)

## Rational families

Let `P₀`, `P`, `Q` be rational families between the same induced representations and `a` a
regular function (`RegularFunction`).

- `Langlands.NormalizedIntertwining.continuous_denAt`: `t ↦ P.denAt t` is continuous (it is analytic,
  `analyticOnNhd_regularEval`).
- `RationalFamily.smul_cross_eq_of_cross_eq`: if `P.den · P₀.num = P₀.den · P.num` and
  `P₀.den · Q.num = Q.den · a · P₀.num` at every parameter, then
  `Q.den · a · P.num = P.den · Q.num` at every parameter.
- `RationalFamily.num_eq_zero_of_cross_eq`: if moreover `P` is regular at `s` and `a(s) = 0`,
  then `Q.num s = 0`.
- `RationalFamily.value_eq_zero_of_cross_eq`: under the same hypotheses `Q.value s = 0`.

Proof of `smul_cross_eq_of_cross_eq`. Let `R = P.scale a 1` (module `PresentationCalculus`),
the family with denominator `P.den` and numerator `a · P.num`. Choose `t₀` with
`P₀.denAt t₀ ≠ 0` (`den_ne_zero`); by continuity `P₀.den` does not vanish near `t₀`. There,
multiplying the two hypotheses gives
`P₀.den · (Q.den · a · P.num) = P₀.den · (P.den · Q.num)`, and cancelling `P₀.den` gives the
cross relation `Q.den · R.num = R.den · Q.num`. By
`RationalFamily.cross_eq_of_eventually_cross_eq` (module `PresentationUniqueness`, the identity
theorem for the analytic coefficients of the numerators) it holds at every parameter. At `s`,
`a(s) = 0` makes the left side zero, and `P.denAt s ≠ 0` gives `Q.num s = 0`.

## The polar factor

`pairPolarFactor T i j s` is the regular function
`χ ↦ 1 − q^{s_i − s_j} · χ(x)`, `x = pairUniformizer T i j` (`ϖ` in place `i`, `ϖ⁻¹` in
place `j`), whose evaluation at `t` is `χ_t(x) = q^{−(t_i − t_j)}`; in Lean the coefficient is
`RankinSelberg.spectralPoint q (−(s_i − s_j))`, and `spectralPoint q z = q^{−z}`.
`regularEval_pairPolarFactor` evaluates it to
`1 − q^{(s_i − s_j) − (t_i − t_j)} = 1 − q^{−((t_i − t_j) − (s_i − s_j))}` at `t`, and
`regularEval_pairPolarFactor_self` says that it vanishes at `t = s`. For `i ≠ j` its zero
locus is the union of the hyperplanes `t_i − t_j ∈ s_i − s_j + (2πi / log q) ℤ`; for `i = j` it
is identically zero.

## Normalized operators

Let `σ` be a permutation of the blocks of `π` and `P₀` a normalized presentation of
`N(σ, π, ·)` (`IsNormalizedPresentation`).

- `value_eq_zero_of_isNormalizedHolomorphicAt`: if `N(σ, π, ·)` is holomorphic at `s`
  (`IsNormalizedHolomorphicAt`), `a(s) = 0` and
  `P₀.den · Q.num = Q.den · a · P₀.num` at every parameter, then `Q.value s = 0`. A presentation
  `P` regular at `s` is normalized, so `normalizedPresentation_cross_eq` (module
  `NormalizedValueUniqueness`) gives `P.den · P₀.num = P₀.den · P.num`, and
  `value_eq_zero_of_cross_eq` applies.
- `polarResidue_eq_zero_of_isNormalizedHolomorphicAt`: the case
  `a = pairPolarFactor T i j s`, stated with the explicit factor
  `1 − q^{−((t_i − t_j) − (s_i − s_j))}`. For `π` a pair of blocks, `σ` the transposition and
  `(i, j) = (0, 1)`, its hypothesis is the one of `SpehDiscretePairResidueStatement`.
