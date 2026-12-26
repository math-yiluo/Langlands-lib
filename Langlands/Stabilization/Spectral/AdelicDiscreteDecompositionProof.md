# Proof of the discrete level and projection formulas

The theorem `adelicDiscreteDecomposition` proves
`AdelicDiscreteDecompositionStatement`. This is the distribution formula of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.5.8, together with the coefficient identity (2), in the form described in
`AdelicDiscreteDecomposition.md`. The proof assembles results stated in the
neighbouring modules. It does not follow the printed argument line by line.

## One datum at a time

Fix an `AdelicEndoscopicFamily B` with `B.Inputs N`. For an index $j$ the
datum `B.source j` is a `DiscreteSource` of the spectrum `S.atRam (B.r j)`.
That spectrum has the same constituents as `S` and the ramified set
$\mathrm{ram}\cup r_j$. Two private lemmas of the namespace
`DiscreteSource.Inputs` record what one datum gives.

- `realize`: `adelicTransferRealization`, applied to the fields
  `induction`, `bounds`, `coherent` and `comparison` of
  `DiscreteSource.Inputs`, gives semi-finiteness of the transferred
  coefficients `rows.total` and the identity of their trace with
  `tests.transfer stable`.
- `project`: `adelicTransferBounds` gives, at every level containing the
  ramified set of the datum, the projection of `rows.total` onto a pair
  $(\nu,c^V)$. This is the double sum over source labels that defines
  `DiscreteSource.transferredPart`.

## Summing over the family

Apply `adelicLevelSum` to the weights `B.weight` and the coefficient families
`rows.total` of the data. Its first hypothesis is `realize`. Its level
hypothesis is the field `level` of the family. Its support and archimedean
hypotheses are the fields `support` and `archimedean` of
`AdelicEndoscopicFamily.Inputs`. The weighted family is `B.coefficients` by
definition, so `adelicLevelSum` gives its semi-finiteness. For each level
$V\supseteq\mathrm{ram}$ it also gives the following.

- The projection of `B.coefficients` onto $(\nu,c^V)$ is the finite sum over
  `B.E V` of the weighted projections. Each $j\in E(V)$ has
  $r_j\subseteq V$ by `level`, hence $\mathrm{ram}\cup r_j\subseteq V$, so
  `project` turns each summand into `transferredPart`. The result is
  `B.atPair V ν c`.
- For a test $f$ with units outside $V$, the trace of a datum outside
  `B.E V` vanishes. By `realize` that trace is the datum's transfer, so the
  series over all data of the weighted transfers has finitely many nonzero
  terms. `hasSum_sum_of_ne_finset_zero` gives its sum as the finite sum over
  `B.E V`.
- For the same $f$ the trace of `B.coefficients` is the finite sum over
  `B.E V` of the weighted traces of the data.

To show that the trace of `B.coefficients` is `B.distribution`, take any test
$f$. Applied to the semi-finite family `B.coefficients`, `adelicUnitSum`
gives a level $V\supseteq\mathrm{ram}$ outside of which $f$ has unit
components. At that level the finite trace formula and `realize` give
`∑ j ∈ B.E V, B.weight j * transfer`. By the preceding point this equals the
`tsum` defining `B.distribution`.

For matching tests at $j\in E(V)$, apply `adelicTransferTrace` to the
datum. The field `bad` of `DiscreteSource.Inputs` puts the bad places of the
matching inside $\mathrm{ram}\cup r_j\subseteq V$. A test with units
outside $V$ therefore has a match at level $V$. Every match `g` satisfies the
matching relation of the transfer rows (`TransferTests.IsMatch.adelic`). The last clause of
`adelicTransferTrace` then gives the equality of the transfer with the trace
of the smaller stable coefficients at `g`.

## The stable discrete subtraction

Let $d$ be semi-finite with trace `disc`. Put
$b = \texttt{B.stableCoefficients}\ A\ d = d - \texttt{B.coefficients}$.
`AdelicSpectrum.isSemiFinite_sub` gives semi-finiteness of $b$.
`AdelicSpectrum.trace_sub` with the identity of the first part gives
$\operatorname{tr} b = \texttt{disc} - \texttt{B.distribution}$, which is
`B.stableDiscrete A disc`. A projection `AdelicSpectrum.part` is a composite
of two indicator functions, and indicators commute with pointwise
subtraction. Hence the projection of $b$ at $(\nu,c^V)$ is that of $d$ minus
`B.atPair V ν c`. Applying `adelicUnitSum` to $b$ and rewriting its total
trace gives the finiteness of the sums over $c^V$, their convergence to the
traces at $\nu$, and the absolutely convergent sum over $\nu$ with value
`B.stableDiscrete A disc f`. The sums are never exchanged.

The hypothesis `B.Exhausts true` is not used in this part. The proof thus
holds for any family satisfying `B.Inputs N`, in particular for the proper
family of X.5.8.
