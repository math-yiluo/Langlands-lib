# The geometric expansions of Theorem 10.1

`GeometricLeviExpansionStatement` concerns James Arthur, *A stable trace
formula I. General expansions*, §10, pp. 131–136. It applies on a fixed
test \(f\) in the geometric test space for the multiple group \(G\), the
set of places \(V\) and the central data \((Z,\zeta)\). The trace
recursion is `GeometricTrace`, whose defining equations are (10.1) and
(10.2). The differences subtract the orbital forms of §7.

## Normalization and statements

The coefficient in (10.3) on p. 131 is printed as a product of two
orders. The change from (10.9) to the final sum on pp. 135–136 and the
comparison with the invariant expansion on p. 136 give the ratio
\[
 c_M=\frac{|W_0^M|}{|W_0^G|}.
\]
`ratio` uses the order of the kernel of the Weyl stabilizer projection
divided by the order of the ambient Weyl group. The Levi family is the
proper part of `OrbitalLevis`. Its members carry actual Levi embeddings,
the common place set and compatible central data.

`endoscopicSum` and `stableSum` are the two right hand sides
\[
 \sum_M c_M\sum_{\gamma\in\Gamma^{\mathcal E}(M,V,\zeta)}
       a^{M,\mathcal E}(\gamma) I_M^{\mathcal E}(\gamma,f),
 \qquad
 \sum_M c_M\sum_{M'}\iota(M,M')\sum_{\delta'}
       b^{\widetilde M'}(\delta') S_M^G(M',\delta',f).
\]
Here `LeviRows.evaluate` retains the weights and coefficients from
`weightedRows` and evaluates them against the stable local values.
Proper datum coefficients use their zero extensions to the stable
auxiliary basis. The identity label uses the stable orbital domain.
The statement gives finite support at each Levi for the first sum
and at each Levi and datum for the second in the quasi-split case.
It asserts (10.6) equals (10.7), then (10.3) for arbitrary \(G\)
and (10.4) for quasi-split \(G\).

The extra `StableLocal` hypothesis of the remark on p. 132 requires
the local distributions to kill stably null tests and the distributions
for every proper datum to vanish. Only under that hypothesis the last
clause gives (10.5), with the identity contribution
\(\sum_M c_M\sum_{\delta\in\Delta(M,V,\zeta)} b^M(\delta)S_M^G(\delta,f)\),
and vanishing of this expression on stably null tests.

## Induction and other inputs

* The smaller auxiliary groups in `GeometricTrace` have stable traces
  on the stable quotient. `Inputs` uses matched tests, the support
  hypotheses of the orbital recursion, and transfer on the auxiliary
  bases. The smaller groups are those of `AuxiliaryTransfer`, including
  the quasi-split step at equal derived dimension for a non-quasi-split
  group.
* For each such proper auxiliary group, `LeviComparison.expansion`
  is its smaller stable expansion (10.4) on the matched test, after
  subtraction of the orbital term. The pair classes identify its
  individual proper Levi sums with the extension-side auxiliary sums.
  `support` is the fixed-test support at each extension. The Weyl
  actions, extension weights, orbit labels and term transports are
  inputs to the two counting arguments.
* `formula` is the local identity from (6.2) or (9.1), and `vanishing`
  is the input from Theorem 9.1 for the rational Levi maps. The
  surviving terms transport to `weightedRows`, hence to values given
  by (6.4) and Proposition 6.2 on the individual stable indices.
  In the quasi-split case `labels`, `ratio`, `rows` and `stable`
  identify the Levis of the quasi-split realization with those of \(G\)
  and transport each coefficient and value.
* `WeightedInputs` uses the support conditions and part (b) of Global
  Theorem \(1'\) on quasi-split proper Levis. These Levis have strictly
  smaller derived dimension. For quasi-split \(G\), the Levis are
  quasi-split and `InvariantInput` supplies the invariant geometric
  expansion, the ordinary support and the local identifications on the
  ordinary domain from (6.3) and (6.5). The coefficient identification
  (7.2) is part of the weighted conversion.

The first conjunct `LeviComparisonFormula` isolates the common
rearrangement with an arbitrary auxiliary difference and arbitrary
individual rows. It also serves the parallel calculation starting
from (10.12) on pp. 138–139, where the expansion and local inputs
have different meanings. No spectral identity or stabilization
on \(G\) enters the statement.
