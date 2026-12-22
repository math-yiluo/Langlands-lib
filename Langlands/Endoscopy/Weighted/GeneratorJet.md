# Checking quotient jets on basic invariants

For two algebra maps $f,g:A\to K$ to a valued field, `JetValues` records
that $v(f(a)-g(a))\ge d$ for every $a\in A$. In a polynomial presentation
of the toral quotient, a section is specified by its values on the basic
invariants. The following elementary argument converts bounds on these
coordinates into bounds on arbitrary functions on the quotient.

Suppose $d\ge 0$ and the coefficient field $k$ is finite. On a set of
algebra generators assume both that $f$ takes integral values and that
the two maps agree to depth $d$. `JetValues.on_adjoin` propagates both
properties to the generated algebra. Constants are integral by finiteness
of $k$, and the additive step follows from the valuation inequality. For
the multiplicative step, the two properties imply that $g(b)$ is also
integral. Use

$$
f(ab)-g(ab)=f(a)(f(b)-g(b))+(f(a)-g(a))g(b).
$$

The proof needs no invertibility assumption on any degree. With a polynomial
presentation, apply the result to the coordinate variables and use
surjectivity of the presentation. In particular `jetValues_iff_generators`
allows any system `Ngo.ToralGenerators` of homogeneous basic invariants,
provided the first point is integral on those generators. This gives the
same valuation depth on the entire invariant ring.
