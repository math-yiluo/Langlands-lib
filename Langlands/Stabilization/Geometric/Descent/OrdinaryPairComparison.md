# Choice of measures in ordinary descent

Arthur, *A stable trace formula I. General expansions*, §2, pp. 27–28,
(2.4), recalls the original descent formula for a rational Jordan product
$c u$. Its factors are the indicator for ellipticity and conjugacy into
the outside levels, the inverse order of the stabilizer of the local
class of $u$ in the rational component group of the centralizer of $c$,
and the raw unipotent coefficient. Part II, *Global descent formulas*,
§1, pp. 12–13, invokes this identity and I (2.6) to derive II (1.4).

`InvariantTerm.OrdinaryDescent` specifies the input used here at the
fixed semisimple lift. For each rational pair meeting the levels whose
ambient orbital label is admissible, it requires a pure rational
representative in the component and full local class of the unipotent
factor, measures on the two lifts realizing ratios to the respective
bases, and (2.4) with these measures. In addition to the scalar identity
it requires agreement of ordinary orbital integrals on test pairs with
matching normalized regular germs (`MatchesMeasure` with scale one).
This is an explicit measure compatibility hypothesis. The input does
not select a common system of descendant measures for all pairs.

`rematch` uses the ratios of I §1, pp. 18–19, (1.4). Suppose a second
representative has the same unipotent label and the two descendant
ratios are $r$ and $s$, respectively. On matched tests the first
integral is $r/s$ times the second. By `RawSource.product_eq` the first
raw scalar is the second divided by $r/s$. This uses the unipotent
projection characterization, finiteness of rational unipotent labels at
each single place and the elliptic inputs for the descendant.

`OrdinaryDescent.comparison` deduces `RawComparison` for any measured
system of pure representatives. Admissibility follows from the equality
of ambient semisimple classes. The class criterion for unipotent labels
identifies the prescribed representative with the one in the input at
the level of orbital labels, since the Jordan product has the prescribed
factor. Applying `rematch` leaves the ambient measure, indicator and
stabilizer unchanged. No central unit stabilizer is inserted in (2.4).
