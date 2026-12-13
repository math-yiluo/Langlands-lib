# The linear segment attached to a covering head

`LiftExponent.exists_linear` packages the passage from a genuine
irreducible essentially square-integrable representation with central
character to a linear segment head. This step of the argument for Zou,
*Local metaplectic correspondence and applications* (2023), Proposition
3.14 (3), assumes the metaplectic correspondence and the linear
classification of essentially square-integrable representations.

For the Steinberg cocycle with determinant twist, the section on scalar
matrices with entries $a^n$ is multiplicative in $a$. Indeed, rewrite
the cocycle as a single Steinberg cocycle and evaluate it on the constant
diagonals. The torus pairing is multiplicative in its first argument,
whose entries are $n$-th powers, and every coefficient has $n$-th power
one. Hence the cocycle factor in the product of sections is one.

Composing this central section with the given character gives a linear
scalar character trivial on the $n$-th roots of unity. On the central
kernel, the given character agrees with the genuine character by comparing
their actions on a nonzero vector. These compatibilities allow the
cover-to-linear direction of `KPMetaplecticCorrespondenceStatement`.
The first clause of `SegmentHeadSquareIntegrableStatement` identifies
the resulting linear representation with a reindexed segment head.
Transport the character relation across this equivalence. The scalar
character also passes through the surjective intertwiner after identifying
the ranks and removing the identity reindexing.
