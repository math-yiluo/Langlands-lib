# The Casimir identity for root data of type E₈

In `Langlands.LinearAlgebra.E8Casimir`, `Langlands.E8Casimir.IdentityStatement`
concerns a reduced integral root datum \(P\) with finitely many roots and
a base whose simple roots are numbered by `Fin 8`. Their Cartan pairings
are the entries of `CartanMatrix.E 8`. If the coroots span the
cocharacter lattice over \(\mathbb Z\), the sum over all roots satisfies

\[
  \sum_{\alpha}\langle x,\alpha^\vee\rangle\,\alpha=60x
\]

for every \(x\) in the character lattice.

`sum_toLinearMap_coroot_smul_root` proves the identity using the integral
simple-reflection rule from `Langlands.LinearAlgebra.RootReflectionCoefficients`.
The coefficient vectors are obtained by closing the eight coordinate
vectors under the simple reflections. Each nonnegative vector
is listed as a hexadecimal numeral, with the digit of vertex zero
at the right. The negative vectors are represented by the opposite
integers. Lean checks the finite certificate in the kernel. It verifies
that the codes are strictly ordered and recoverable from their vectors,
that all coordinate vectors occur, and that negation and each simple
reflection give the vector at the computed index. It also verifies that
each vector is a signed coordinate vector or is the simple reflection
of a vector with smaller absolute code.

By symmetry of the Cartan matrix, simple reflection acts by the same
rule on the coefficients of a root and the coefficients of its coroot.
Induction on the absolute code realizes each listed vector by such a
root and coroot. Conversely, induction on roots by simple reflections
and negation shows that every root occurs. Linear independence of
the simple roots and distinctness of the codes give a bijection with
the 240 indices.

Write \(c_a\) for the column of coefficients at index \(a\) and \(A\)
for the Cartan matrix. The kernel checks
\(\sum_a c_a c_a^{\mathsf T}A = 60I\) entry by entry. With the bijection,
this matrix calculation evaluates the root-coroot sum against each
simple coroot. The simple coroots span the cocharacter lattice by the
coroot span hypothesis, and the pairing is perfect. These facts give
the identity on the full character lattice.

`card_and_card_negative_endpoint` uses the same bijection to count the roots
and to count the roots pairing negatively with a cocharacter whose simple-root
pairings are zero except for a one at vertex seven. The pairing of each root
with that cocharacter is its coefficient at vertex seven. The kernel checks
that this coefficient is negative for 57 of the 240 vectors.

`exists_weyl_highest_and_negativeEndpoint` uses the same enumeration
for the Weyl normalization in Platonov and Rapinchuk, §6.8, Proposition
6.24, printed pp. 391–392. Simple reflections give increasing paths in
the ordered codes from every root to the highest root, whose coefficient
vector is \((2,3,4,6,5,4,3,2)\). The kernel checks that roots pairing to
minus one with the highest root have coefficient \(-1\) at vertex 7.
The other seven simple reflections fix the highest root. Within the set
of codes with coefficient \(-1\) at vertex 7, those reflections give
increasing paths to the negative simple root at that vertex. Composing
the two paths sends the ordered pair to the prescribed pair.
