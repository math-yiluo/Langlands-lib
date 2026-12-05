# Strict spectra and unitarizable socles from standard cuspidality

The theorems `hasStrictKPMaximalJacquetSpectra_of_profileNorms` (module
`KPProfileMaximalStrictSpectra`) and `exists_isUnitarizable_of_profileNorms`
(module `KPUnitarizableSocle`) assume that the genuine representation `τ` of
the uniform covered Levi is quasicuspidal (`IsKPLeviQuasicuspidal`). Metaplectic
tensor products of cuspidal representations come instead with standard
cuspidality of the transport of `τ` to the covered standard Levi
(`IsKPStandardCuspidal`). This module states both theorems under that
hypothesis.

## Setting

As in `KPUnitarizableSocle`: `F` is a nonarchimedean local field, `σ` a cocycle
of `GL_{md}(F)` with values in the `n`-th roots of unity, `D` local splitting
data for its projection, `hn : (n : F) ≠ 0`, and `ε` a faithful character of the
coefficients. `B = BlockShape.uniform m d hd` is the uniform shape with `m`
blocks of size `d > 0`, `I` its root set, and `κ`, `H`, `c`, `mB` are the data
of `coveredLeviBlockScalarPower`. `A` is the pullback of `τ` along
`kpShapeLeviEquiv σ D I` to `kpStandardLevi σ I`.

## Statements

- `hasStrictKPMaximalJacquetSpectra_of_profileNorms_of_standardCuspidal`: the
  hypotheses and conclusion of `hasStrictKPMaximalJacquetSpectra_of_profileNorms`,
  with `IsKPStandardCuspidal σ D hn I A` in place of quasicuspidality of `τ`.
  Let `τ` be irreducible, let the `n`-th power of the lifted uniformizer in
  block `i` act on `τ` by `zf i`, and let `A` have the regular central character
  `χ`. Let `π` be a genuine subquotient of the normalized induction of `τ` whose
  pullback to the covered Levi of the full root set embeds in the Levi induction
  of `A`. If for every `0 < j < m` and every Jacquet profile `e` of `π` the
  product of `‖zf (e p)‖` over the first `j` blocks `p` is below `1`, then `π`
  satisfies `HasStrictKPMaximalJacquetSpectra`.
- `exists_isUnitarizable_of_profileNorms_of_standardCuspidal`: the hypotheses
  and conclusion of `exists_isUnitarizable_of_profileNorms`, with
  `IsKPStandardCuspidal σ D hn I A` in place of quasicuspidality of `τ`. Assume
  `m > 0`, `τ` irreducible with the block scalars `zf` and the regular central
  character `χ` of `A` as above, and the centre of the cover acting on `τ`
  through a unitary character `ω`. Let `V` be an irreducible smooth
  representation of the covered standard Levi of the full root set with an
  injective morphism into the Levi induction of `A`, such that for all
  `0 < j < m` and every Jacquet profile `e` of `V` the product of `‖zf (e p)‖`
  over the first `j` blocks is below `1`. Then there is a genuine irreducible,
  admissible and unitarizable representation `π` of the cover whose pullback
  along `kpWholeLeviEquiv σ D` is isomorphic to `V`.

## Proof

`isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape` (module
`KPLeviQuasicuspidalOfStandard`) turns standard cuspidality of `A` into
quasicuspidality of `τ`. Both theorems then apply the corresponding theorem
with the quasicuspidality hypothesis.

## References

- Kaplan, Lapid, Zou, *Classification of irreducible representations of
  metaplectic covers of GL(r)*, Represent. Theory 27 (2023), 1041–1087, §7.1
  after Proposition 7.2 (printed p. 1082).
- Lapid, Mínguez, *On parabolic induction on inner forms of the general linear
  group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016),
  2347–2400 (manuscript arXiv:1411.6310v3), Appendix A (by Lapid, Mínguez and
  Tadić), Lemma A.3.
