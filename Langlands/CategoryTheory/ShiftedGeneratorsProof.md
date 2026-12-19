# Proving the expansion in shifted generators

`Langlands.CategoryTheory.shiftedGenerators` proves `ShiftedGeneratorsStatement`.
It gives the direct sum argument for the Künneth calculation using only
shifted composition and adjunction.

Fix a total degree $n$. The equivalence `transpose` sends an arrow
$B\to B[n]$ to a map $A[-n]\to G(B)$ by moving the shift to the source,
identifying $F(A[-n])$ with $B[-n]$, then applying adjunction. This
operation preserves finite sums.

A coefficient for the $j$-th generator in degree $n$ is an arrow
$y_j:A\to A[n-d_j]$. The equivalence `coefficient` takes it to an arrow
$c_j:A[-n]\to P_j$ by composing in shifted degrees with the isomorphism
$a_j:A\simeq P_j[d_j]$ and moving the shift back to the source.
The identity `transpose_term` says that the product of the $j$-th
generator with the pulled back coefficient transposes to $s_j\circ c_j$.
It follows by compatibility of pullback with shifted composition,
naturality of the shift comparison at the transposed inclusion, and
naturality of adjunction in the source. In particular the order of the
factors never needs to be reversed.

Thus the degree-$n$ expansion becomes the sum of the maps $s_j\circ c_j$.
The lemma `split` shows that the three splitting identities make
$(c_j)_j\mapsto\sum_j s_j\circ c_j$ bijective, the inverse composing with
the projections. The lemma `degree` combines it with `transpose` and the
equivalences `coefficient` to prove bijectivity in each degree; there the
$j$-th term `term` is the product of the $j$-th generator with the image of
a coefficient of degree $n-d_j$, as `term_eq` computes.

The lemma `coordinate` computes the degree-$n$ coordinate of a map of
degree $d$ by induction on a direct sum, using only the input coordinate at
$n-d$. The lemma `total` passes from the degreewise statement to the
direct sums. For injectivity of the total expansion, equality at each
degree gives equality of all input coordinates by the degreewise result.
For surjectivity, lift a homogeneous target of degree $n$ by placing its
coefficients in degrees $n-d_j$, then use direct sum induction to lift any
finite sum of homogeneous targets.

The theorem applies `total` to the maps $y\mapsto x_j F_e(y)$ on the
total rings. On a homogeneous coefficient of degree $n-d_j$ such a map
equals the inclusion of `term` in degree $n$, by `map_incl` and the
product formula for homogeneous elements.
