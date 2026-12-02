# Joint continuation of the cuspidal-pair Eisenstein series for number fields in `Type`

Module `Langlands.Global.Factors.CuspidalPairEisensteinJointContinuationUniverseZeroStatement`
defines the proposition
`Langlands.Global.CuspidalPairEisensteinJointContinuationUniverseZeroStatement`.
It states the result and does not prove it. Its value is
`CuspidalPairEisensteinJointContinuationStatement.{0}`. This is the instance of the
universe-polymorphic statement
[`CuspidalPairEisensteinJointContinuationStatement`](CuspidalPairEisensteinJointContinuationStatement.md)
for number fields `F : Type`. The name lets a proof state this instance as its exact
target.

## Statement

Let `F : Type` be a number field with `[CompactSpace (AdeleQuotient F)]`, let `r t : ℕ`
and \(N=r+t+2\). Let `T : CuspidalOperatorRealization F r` and
`T' : CuspidalOperatorRealization F t` both satisfy `HasUnitaryCentralCharacter`, and let
`φ` satisfy `CuspidalPairEisenstein.IsSection T T' φ`. Then there are a function
`E : ℂ → AdelicGL F N → ℂ` and a real `σ` such that:

1. `E s = CuspidalPairEisenstein.eisensteinSeries F φ s` whenever
   \(\sigma<\operatorname{Re}s\).
2. For every \(s_0\in\mathbb C\) there are `m : ℕ`, an open set `W` containing \(s_0\) and
   `h : ℂ → AdelicGL F N → ℂ` such that \((s,g)\mapsto h(s,g)\) is continuous on
   \(W\times\mathrm{GL}_N(\mathbb A_F)\), \(s\mapsto h(s,g)\) is complex differentiable
   on \(W\) for every \(g\), \(h(s,\gamma g)=h(s,g)\) for \(s\in W\) and
   \(\gamma\in\mathrm{GL}_N(F)\) (`AdelicGL.rational`), and
   \(h(s,g)=(s-s_0)^m\,E(s,g)\) for \(s\in W\), \(s\ne s_0\).
3. If \(\operatorname{Re}s_0=0\), then \(m=0\) and \(h(s_0,\cdot)=E(s_0,\cdot)\) for the
   same local data.

The sections are the actual sections of the normalized induced representation from
\(\pi\otimes(\pi')^\vee\) on the upper block parabolic of type \((r+1,t+1)\), and
`eisensteinSeries` is the actual unconditional Eisenstein sum with the twist
\(\delta_P^{s/N}\), as defined in
[`CuspidalPairEisensteinSeries`](CuspidalPairEisensteinSeries.md). The paired Markdown of
the universe-polymorphic statement explains each clause.

## Why the number field is in `Type`

The universe-polymorphic statement quantifies over `F : Type u`. The imaginary-axis clause
is reached through square-integrable inducing data. Both `IsSquareIntegrableInducedForm`
(module `Langlands.Global.AdelicSquareIntegrableInducedForms`) and
`RestrictionSplitCentre.canonicalMeasure` are defined for `F : Type`, because the Weil
restriction to `ℚ` is taken inside one universe. The holomorphy statement
`EisensteinImaginaryAxisHolomorphyStatement` for those data is likewise stated for
`F : Type`. The comparison with the group-scheme formalism, the regularity of the line
and the first two clauses do not need this restriction.

## Relation to other results

The theorem `CuspidalPairEisenstein.cuspidalPairEisensteinJointContinuationFromGeneral` in
[`CuspidalPairEisensteinJointContinuationFromGeneralStatements`](CuspidalPairEisensteinJointContinuationFromGeneralStatements.md)
derives `CuspidalPairEisensteinJointContinuationStatement.{0}`, the value of this
proposition, from `EisensteinMeromorphicContinuationStatement.{0}`,
`EisensteinJointRootHyperplaneStatement.{0}` and
`EisensteinImaginaryAxisHolomorphyStatement`.

`CuspidalPairEisenstein.cuspidalPairEisensteinHolomorphyReduction.{0}`, in
[`CuspidalPairEisensteinHolomorphyReduction`](CuspidalPairEisensteinHolomorphyReduction.md),
turns this proposition into `CuspidalPairEisensteinHolomorphyStatement.{0}` by
integration over the compact unipotent quotient.

## Sources

The statement specializes Mœglin–Waldspurger, Chapter IV, to the line of parameters
\(s\mapsto\pi\otimes(\pi')^\vee\otimes\delta_P^{s/N}\) of Shahidi (1981), §5. The
correspondence of each clause with the source is given in the paired Markdown of
`CuspidalPairEisensteinJointContinuationStatement`.

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*,
  Cambridge University Press, 1995: II.1.5, pp. 85–86 (convergence, clause 1);
  IV.1.8, IV.1.9 (b)–(d) and IV.1.11 (a), pp. 140–141 (continuation and local pole
  clearing, clause 2); IV.1.11 (b), p. 141 (holomorphy on the imaginary axis, clause 3).
- F. Shahidi, *On Certain L-Functions*, Amer. J. Math. 103 (1981), 297–355: §5, proof
  of Theorem 5.1, pp. 351–352.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), 187–234: Theorem 2.3 (1) and (6), p. 191.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
  series*, Clay Math. Proc. 13 (2011), 309–331: §2, p. 311, and Proposition 6, p. 329.
