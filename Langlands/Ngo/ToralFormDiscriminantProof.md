# Reflection signs and the discriminant of invariant rows

`toralFormDiscriminant` proves `ToralFormDiscriminantStatement` by applying
`toralFormDiscriminant_of_rootPrime` to `toralRootPrime`.
It uses the full product in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010),
§1.10, p. 20, with the characteristic hypothesis of §1.1, p. 8.
The divisibility argument is a derived polynomial calculation. For the
full product $D=\prod_{\alpha\in\Phi}d\alpha$ and the row matrix $M$ of
any invariant family of the correct size, it gives $D\mid (\det M)^2$.

Write $S$ for the symmetric algebra. The proof uses the semilinearity
identity `toralFormAction_smul` from [ToralDifferential](ToralDifferential.md).
Expand every form in the basis obtained by extending the lattice basis
twice. If $M$ is the resulting matrix of rows and $U$ represents the action
on the character factor extended to $S$, the new rows form $g(M)U^t$, as
proved in `toralFormRows_action`. For fixed forms this equals $M$. When $g$
is a root reflection, `Langlands.LinearAlgebra.WeylCharacter.det_reflection`
gives determinant $-1$ on the lattice. Base change preserves that value,
so $g(\det M)=-\det M$.

Modulo the root polynomial, the reflection acts trivially on every lattice
linear function by the reflection formula. These generate $S$ as an algebra.
Hence every polynomial negated by the reflection is killed by two in this
quotient. A root and its opposite have opposite heights, so in the presence
of this root the height bound makes two nonzero in the field. It follows
that the root polynomial divides the determinant. This reasoning takes
place in the quotient ring and works over finite fields.

Finally split the roots by the sign of their nonzero heights.
`ToralRootPrimeStatement` gives prime factors that cannot divide one
another within either half. Induction on each finite set of primes shows
that their product divides the determinant. Multiplication of the two
divisibilities proves the assertion for the square. If the root system
is empty, both products are one and no argument about the characteristic
is needed.
