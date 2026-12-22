# Principal square roots for nearby root values

For a field with additive valuation $v$, `PrincipalSquareRoot` of $a$
means a unit $z$ satisfying $z^2=a$ and $v(z-1)>0$. If $v(2)=0$, this
unit is unique whenever it exists. Indeed two different square roots
would be opposites, so the sum of their differences from one would be
$-2$, contradicting positive valuation. In a separably closed field,
$v(a-1)>0$ also implies existence. Take any square root $x$ using the
invertibility of two. The factorization
$a-1=(x-1)(x+1)$ gives positive valuation for at least one factor, so
one of $x,-x$ works. This condition is preserved by any field
automorphism preserving the valuation.

Now let $j$ identify the two separable closures of an unramified stage.
For a `ToralMatch` between $X$ and $Y$, the ratio
$$
  a_i=\frac{Y(\alpha_i)}{j(X(\alpha_i))}
$$
has $a_i-1$ of positive valuation in the upper closure. Indeed the
strict comparison of the root value with the difference in the lower
closure transfers through $j$ by the comparison of separable closure
valuations. Multiplying the difference $a_i-1$ by the denominator gives
the upper difference of root values.

Assume that every divisor of the ambient Weyl group order has valuation
zero in the lower closure. At each root the associated reflection has
order two, so $2$ has valuation zero there and hence also in the upper
closure. This argument needs a root only when constructing a square
root for its ratio. `ToralMatch.rootSqrt` selects the unique principal
square root of $a_i$. It is unchanged for the opposite root and
transforms under a Galois element taking numerator and denominator to
the corresponding values at another root. Both assertions follow from
uniqueness and the latter uses Galois invariance of the valuation. These
properties provide compatible choices for products of coroot values
when comparing normalizations at nearby parameters.
