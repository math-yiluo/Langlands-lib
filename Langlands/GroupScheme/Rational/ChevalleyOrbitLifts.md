# Galois-invariant lifts for simple-root orbits

This module supplies the pinned normalizer elements used in the height descent for
Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §2.9(c), Lemma 2.9.14.
The construction uses the description of simple-root orbits in §2.6. A simple root
in such an orbit belongs either to a singleton block or to an adjacent pair of type
\(A_2\). Roots in distinct blocks of the orbit are orthogonal.

The block lift is the pinned simple reflection in a singleton and the product
\(n_a n_c n_a\) in an adjacent pair \(\{a,c\}\). The pinned braid relation with
exponent three gives the same product from either root. In an adjacent pair the
product acts on characters as the reflection in \(a+c\). Orthogonal pinned lifts
commute, as follows by specializing the commuting root factors at zero. Thus the
block lifts commute across the orbit. Galois transport permutes the factors of
`GaloisCompatiblePinningData.orbitLift`, so it fixes the product as a normalizer point.

The character action of the product subtracts, for each block, its root times the
pairing with its coroot. Orthogonality ensures that each block reflection fixes the
root of every other block. If the product sends a positive root to a negative root,
some block is the first factor to change its sign. A simple reflection can change
the sign of a positive root only at its own simple root. In the three reflections
of an adjacent block this restricts the input to \(a,c,a+c\). The other blocks fix
all three roots, so the input of the full product is itself one of those roots.
