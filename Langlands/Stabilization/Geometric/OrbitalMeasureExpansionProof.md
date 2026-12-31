# Proof of the finite orbital expansion

`orbitalMeasureExpansion` proves `OrbitalMeasureExpansionStatement`.
Write $C_i$ for the conjugacy class of $x_i$. The proof obtains its Borel
measurability from `conjugacyMeasure`. The classes are disjoint by the
hypothesis on the representatives. Under the almost everywhere covering
hypothesis, restricting to their union leaves $\mu$ unchanged. Additivity
of restriction therefore writes $\mu$ as the finite sum of its restrictions
to the $C_i$.

For the orbit map $p_i(G_{x_i}g)=g^{-1}x_i g$ and the chosen quotient
measure $m_i$, the second part of `conjugacyMeasure` gives
$$\mu|_{C_i}=c_i(p_i)_*m_i,\qquad c_i\ne 0\ \Longleftrightarrow\ \mu(C_i)\ne 0.$$
This also gives the expansion of $\mu$ on summing over $i$.

The same theorem proves that each $p_i$ is a measurable embedding. Composing
$f$ with that embedding gives the orbital integrand, as checked on coset
representatives. The change of variables for measurable embeddings transports
integrability and the integral from the quotient. Multiplication of a measure
by the finite scalar $c_i$ preserves integrability and scales the integral.
Summing gives integrability for $\mu$ and the equality
$$\int_G f\,d\mu = \sum_i c_i \int_{G_{x_i}\backslash G} f(p_i(q))\,dm_i(q).$$
Here we only require integrability of each $f\circ p_i$ on its quotient.

For the parameter criterion, intersect the nonempty interior attached to
almost every $y$ with the dense subset. Any parameter in the intersection
gives an image conjugate both to $y$ and to some $x_i$. This proves the
covering hypothesis. When $c_i\ne0$, the measure restricted to $C_i$ is
nonzero. Hence one can choose a point in $C_i$ satisfying the same interior
condition, and its open set of parameters works for $x_i$ by transitivity.
Only the open subsets in this hypothesis enter the argument. No continuity
or measurability of the parameter map is required.
