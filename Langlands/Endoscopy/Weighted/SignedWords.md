# Signed cycles from two families of pinning words

This gives an algebraic construction of the cochain used in the common
root coordinates for the descent of Mœglin–Waldspurger I.6.3(13).
It treats the two sides of the pairing uniformly.

For a product $hk$ the double inversions are the positive roots $i$
whose preimage under $h$ is negative and whose corresponding positive
root `back h i` has negative preimage under $k$. The operation
`doubleProduct` evaluates the coroot product on these indices.
`SignedAction.Words` assumes two families of lifts $n,m$, their
multiplication formulas on the right by a generator with respective
double products $D_A,D_B$, and a torus coordinate $y$ for
$$
n(h)\,h(g)\,m(h)^{-1}g^{-1}.
$$
The second lift uses the torus identified by $g$. The action on the
first torus is given by $n$, and $y$ satisfies the point equation.
`ratio_mul` multiplies the displayed words in the order that cancels
the two intervening conjugators. The resulting defect is $D_A/D_B$.

Let $z_i$ be the root value at the point, and let $f_i$ be inversion
arguments equivariant under the unsigned permutations and scalar action.
Assume
$$
\frac{f_i(z_i)}{f_i(z_i^{-1})}\frac{A_i}{B_i}=z_i.
$$
`inversion_double` reindexes the second inversion product by `back h`.
Root values are invariant under the point action because roots kill
the differential. A sign change therefore inverts the argument of $f_i$.
Only double inversions contribute a discrepancy, and the displayed
equation cancels it against the inverse coroot evaluated at $z_i$.
`Words.input` multiplies $y$ by the inversion product. Its point
equation follows because the differential kills coroots. Given regularity
of the resulting cochain, these formulas supply `SignedAction.Input`
on the reference group and the simple reflections.
