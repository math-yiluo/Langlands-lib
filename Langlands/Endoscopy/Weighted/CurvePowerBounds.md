# Valuative bounds on powers over a curve field

Let $L/k$ be a field extension of transcendence degree at most one. For
$x∈L$, `BoundedPowers k x` means that in every valuation ring $V$ of $L$
containing the image of $k$, there exists a nonzero $d∈L$ with
$d x^n∈V$ for all natural numbers $n$. The denominator may depend on $V$.
This criterion is useful for values of characters of a generic torus when
the powers of an element admit integral representatives.

`BoundedPowers.integral` proves that $x$ is integral over $k$. Otherwise,
choose a valuation ring containing the integral closure of $k$ and
excluding $x$. Then $x^{-1}∈V$ is transcendental over $k$, so it forms a
transcendence basis. Take $d$ from the bound. Since $d$ is algebraic over
$k[x^{-1}]$, the nonzero coefficient lemma for an algebraic element gives
$d t=p(x^{-1})$ for $t∈k[x^{-1}][d]$ and a nonzero polynomial $p$. The
bound at $n=0$ gives $d∈V$, hence $t∈V$. Thus $p(x^{-1})$ also clears all
the powers.

Write $p=X^r q$ with $q(0)≠0$. Applying this last bound at $r+1$ gives
$xq(x^{-1})∈V$. Subtract the value of $(q(X)-q(0))/X$ at $x^{-1}$ to get
$xq(0)∈V$. Since $q(0)$ is a unit in $V$, this contradicts $x∉V$.

When $k$ is finite, a nonzero value generates a finite field extension
under the bound, so it has finite multiplicative order. For an injective
homomorphism of a group into a finite product of copies of $L^×$,
`finiteOrder_of_characters` applies this to every coordinate of an element
satisfying the bounds. `exists_exponent` uses the product of the coordinate
orders as a killing exponent. Each coordinate is a primitive root of its
order, so the order is nonzero in $L$ and hence invertible in $k$. The
empty product gives exponent one.
