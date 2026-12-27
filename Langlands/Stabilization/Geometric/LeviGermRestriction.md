# Descent of geometric distributions to the central height domain

The products in Arthur, *A stable trace formula III*, §3, pp. 39–41,
(3.10)–(3.12′), are evaluated on distributions. This module gives a
criterion for a product of local geometric distributions to depend only
on the restricted orbital class. It treats ordinary integral coordinates
and finite rows.

## A criterion for descent

Let $R:A.Q\to B.Q$ be a surjective linear map of orbital quotients and
$e$ a map from the indices of $B$ to those of $A$. Assume that
$B_i(Rx)=A_{e(i)}(x)$ and that the range of $e$ belongs to the filter
$L$ on the indices of $A$. Then `GermTensor.descend` gives a linear
equivalence
$$
 \operatorname{geometricAt}(A,L)
 \simeq \operatorname{geometricAt}(B,e^*L)
$$
whose inverse is pullback along $R$.

Indeed, eventual vanishing of the values of $x$ implies eventual
vanishing for $Rx$ along the induced filter. Conversely, if $Rx$ has
zero germ then eventually along $L$ every preimage gives zero,
and eventually a preimage exists. Thus $x$ has zero germ. Pullback is
injective by surjectivity of $R$. Composing with a linear section gives
the inverse since the difference between $x$ and the lift of $Rx$ has
zero germ.

## Products on the Levi

For the measured Levi tests, `germRestriction` uses the ordinary
restriction with $e$ the inclusion of the tuples in the height domain.
`rowGermRestriction` uses the inclusion of the rows whose entire
rectangle of supports is in the domain. The respective evaluation
theorems follow from the inverse law and the formulas of
`LeviMeasuredGerms`. In particular, evaluating the descended distribution
on the restricted class of a representative gives the same coordinate
of `distributionProduct`.

`AtLevel` imposes the local component and quotient height of a specified
base point in the domain. The sum of the local quotient heights agrees
with that of the base point, hence vanishes. Since the set of places
is finite, eventual membership at each place gives the required
eventual membership for the product. For rows the local condition
applies to every term of the local support. This is a sufficient
condition. In particular it does not follow merely from independently
varying the archimedean arguments in neighborhoods of the base point.
