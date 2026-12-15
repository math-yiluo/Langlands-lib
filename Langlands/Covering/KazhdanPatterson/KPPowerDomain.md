# Compact representatives for roots of conjugates

Let $R$ be a finite-dimensional semisimple algebra over a nonarchimedean
local field $F$, and let $\omega$ be a compact set of units in $R$.
For each positive integer $n$, `kpPowerDomain_nonempty` gives a
`KPPowerDomain`. This consists of an invariant clopen set of units containing
every $x$ with $x^n\in\omega$ and a compact subset of that open set meeting
every conjugacy class in it. Invariance also includes roots of conjugates of
points in $\omega$.

First take a clopen neighborhood of the image of $\omega$ under the determinant
of left multiplication, avoiding zero. Its inverse image is an invariant
clopen set of units. Require $x^n$ to lie in this set. Impose also the bound
one on the absolute values of all nonleading coefficients of the characteristic
polynomial of left multiplication by $t^n x^n$, with a fixed nonzero $t$.
This condition is clopen and invariant. At $t=0$ all these coefficients vanish,
so compactness and the tube lemma give a sufficiently small nonzero $t$ that
works for the whole of $\omega$.

For $x$ satisfying both conditions, substitute $X^n$ into this monic
characteristic polynomial. The resulting polynomial still has integral
coefficients and annihilates $tx$ by Cayley–Hamilton. The compact set in
`ConjugationDomain.exists_isCompact_conj_of_integral` thus contains a
conjugate of $tx$. Scale the compact set back by $t^{-1}$ and intersect with
the closed domain to obtain the representatives.
