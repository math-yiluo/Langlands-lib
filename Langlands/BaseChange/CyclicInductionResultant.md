# Galois descent of the resultant in the second transfer factor

For a cyclic extension `E/F`, the upper-triangular product of the
cross-resultants transforms by the sign `(-1) ^ (m (d - 1))` under
the chosen generator. Thus multiplying it by an eigenvector with
the same sign gives an element of `F`. If the matrix is regular
semisimple after restriction of scalars and the eigenvector is
nonzero, this element belongs to `Fˣ`.

The proof separates pairs involving the last index from those that
avoid it. After applying the generator, the latter become the
pairs avoiding the first index. Each of the `d - 1` pairs involving
the last index wraps around and reverses the order of its two
polynomials. Reversing a resultant of two degree-`m` polynomials
contributes `(-1) ^ (m * m)`, which equals `(-1) ^ m`. The generator
therefore acts on the entire product by the asserted sign. The square
of this sign is one. The fixed-field property and regularity then
supply the scalar used in `inductionTransferFactorTwo`.

`cyclicInductionResultant` combines this descent with the order formula
for the norm-kernel character. For unramified finite `p`-adic fields
and a unit eigenvector, the second factor is the uniformizer value of
`κ` raised to the order in `E` of the cyclic resultant product. In
particular its value is independent of the unit eigenvector. The result
uses the two fields at independent universes.

The Galois sign and base-field descent are from Henniart–Herb,
*Automorphic induction for GL(n)* (1995), Lemma 3.2 and §3.3,
pp. 139–140. The eigenvector is taken to be a unit as in §7.8,
pp. 169–170.

The uniformizer-power expression is the form of the Henniart–Herb
factor used in the comparison with Waldspurger's second factor. In
odd degree Waldspurger's factor is one. In even degree it is the
parity sign of the upper-field order of the resultant with the
order-two conjugate. Henniart–Herb §4.1 compares these formulas by
pairing the resultant contributions at cyclic distances `j` and
`d − j`. The possible distance `d/2` gives the order-two term. The
references for this comparison are Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires* (1991), II.4, printed
pp. 857–858, and Henniart–Herb §4.1, printed pp. 147–148.
