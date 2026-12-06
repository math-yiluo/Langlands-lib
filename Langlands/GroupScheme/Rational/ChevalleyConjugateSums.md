# Conjugate-root decompositions

The stabilizer condition in Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), §2.9(c), Lemma 2.9.14 uses decompositions of an absolute root
as a sum of two distinct Galois-conjugate roots. The predicate `IsConjugateSum`
expresses this condition in `ChevalleySteinbergSystem`.

Negation preserves these decompositions because the root permutation of each
Galois element commutes with negation. Applying a Galois element preserves
addition of roots and conjugates the automorphism witnessing the relation between
the summands. A Galois-fixed normalizer point also preserves and reflects the
condition. Its Weyl action is an additive equivalence on characters and its
root permutation commutes with the Galois action.

A conjugate sum has twice the height of either summand, since both summands
have the same height. A simple root has height one, which excludes a conjugate
sum. The sum in an adjacent simple-root block has height two and its two roots
are conjugate. For any decomposition of this sum into distinct conjugate roots,
both summands must have height one and hence be simple. Comparing coefficients
in the simple basis shows that they are the two members of the block in some
order. The same coefficient comparison shows that a Galois automorphism
fixing the block sum fixes both members or exchanges them.
