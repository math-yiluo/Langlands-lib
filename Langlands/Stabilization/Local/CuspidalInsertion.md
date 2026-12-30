# Cuspidality of the inserted tensor on the Levi

`CuspidalInsertion.Statement` supplies the last vanishing step in the geometric
lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, pp. 1228–1229. For the mixed tensor $h^f_V$ of
`MixedDescent.Infinity.h`, every weighted class term at a proper Levi of
$\tilde M$ vanishes under the following hypotheses.

## The expansion on the selected Levi

As in X.2, p. 1148, `Side` fixes a minimal twisted Levi space
$\tilde M_0$ in $\tilde M$. The relation `Below` tests containment of
translated Levi spaces on all test schemes. Minimality excludes strict
inclusions below the base. The enumeration includes exactly once every
proper space $\tilde L$ containing the base, with equality tested by
mutual containment. Each carries a geometric coefficient input identified
with that Levi and its twist.

The coefficient in `Side.ratio` is
$$
\frac{|\operatorname{Norm}_{L(F)}(\tilde M_0)/M_0(F)|}
     {|\operatorname{Norm}_{M(F)}(\tilde M_0)/M_0(F)|}.
$$
`relative` counts cosets of rational transporters of the base to itself
with representative in $L(F)$. The denominator counts all self-transporters
modulo $M_0(F)$ using `LeviSpace.weyl`. The coset description and finiteness
are the setting of `LeviWeylStatement`. This is the twisted convention of
VI.2.7, p. 642, and X.2. In particular the inner case of VI.5.9 does not
justify replacing either normalizer by the normalizer of a split torus for
an outer twist.

Here the terms use the
invariant coefficients and supplied weighted forms on the mixed tensor
space. For each proper Levi and stable class `Side.Splits` requires the form
on that coefficient to be in the span of rows with the indicated splitting
and descent properties.

`Side.geometric` adds these proper terms to the sum on the top Levi. It uses
separate coordinates for that top evaluation, an input $B$ and a test $t$
in its ordinary quotient. Since the conclusion kills the entire proper part,
it holds for any such $B,t$. Its interpretation as the geometric expansion
at $h^f_V$ uses $B$ for $\tilde M$ and a representative $t$ realizing that
tensor on its coefficient rows.
Finiteness of the top sum is separate. Sums over classes use `finsum`.

## The two finite places

`Factors.Splits` is the pure tensor splitting formula with coefficients from
`SinglePlace` and local linear forms. For the two distinct finite places the
following local inputs are used.

* `At` requires relative cuspidality of the original test, and cuspidality of
  its epsilon value on ordinary regular rows from proper Levi spaces, in the
  sense of `EpsilonBound.Cuspidal`.
* `Factors.DescentAt` specifies transitivity on compact constant terms. Each
  proper row there factors through a constant term in the original ambient
  group along a Levi missing every conjugate of the selected Levi. The bottom
  row on almost compact classes is ordinary evaluation at a point coming
  from a proper Levi of the selected one.

The argument uses the direct sum criterion of `SinglePlace.Statement`,
from VI.1.4, p. 597. It needs no measure compatibility and no cusp condition
at infinity. It does not construct splitting formulas or prove the local
cuspidality theorem for the epsilon map.
