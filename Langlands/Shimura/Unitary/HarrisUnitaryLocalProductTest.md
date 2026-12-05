# The product of normalized local unitary character tests

The archimedean model is defined for all \(n\in\mathbb N\). For \(n\geq 1\) the
distinguished factor is \(U(n-1,1)\) with \(K_1=U(n-1)\times U(1)\). It is
noncompact for \(n\geq 2\). The model is trivial for \(n=0\). The other factors
are copies of \(U(n)\) and form the compact complement \(K_c\).

Let \(\nu_i\) be Haar measure at each definite factor, and let \(\mu_c\) be the
pushforward of their product to \(K_c\) along the inverse compact coordinate
map. The mass of \(\mu_c\) is \(\prod_i \nu_i(U(n))\). It is positive and
finite, so normalization gives probability Haar on \(K_c\). This normalized
measure is invariant under inversion.

The function `harrisUnitaryLocalProductTest` is the distinguished test times
the complementary coefficient character, scaled by the inverse mass of
\(\mu_c\). Given a tensor presentation of the complementary type by local
representations \(\tau_i\), the trace of the tensor action is the product of
their characters. The resulting function at the coordinates \((a,(c_i)_i)\)
is
\[
 f(a)\prod_i \frac{\operatorname{tr}\tau_i(c_i)}{\nu_i(U(n))}.
\]

`hasTrace_harrisUnitaryLocalProductTest_iff` compares the scaled function
integrated against the product with \(\mu_c\) to the unscaled function
integrated against the product with probability Haar. Scaling commutes with
product measure and pushforward. The inverse mass is nonzero and finite, so
integrability is equivalent. Linearity of the Bochner integral gives the
same integrated operator on every vector, and the same operator witnesses
both `HasTrace` statements.

The normalization is derived from the compact character tests in Clozel,
*Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)* (1991), proof of Proposition 4.11, equations (4.17) and
(4.20).
