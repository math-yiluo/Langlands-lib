# Normalizing the discrete and tempered factors

These lemmas relate the essential predicates in the correspondence to the square-integrable and tempered predicates in the product classification.

For a character $\chi$ of the degree-$n$ cover, unitarity on the center implies unitarity on the whole group. If $d=\det(p(g))$, then $g^{nr}/s(d^n)$ projects to a determinant-one matrix. By `CentralSimple.Landherr.mem_commutator_of_det_eq_one` this matrix belongs to the commutator subgroup. Surjectivity lifts it to a commutator subgroup element upstairs, on which $\chi$ is trivial. The remaining element of the kernel and $s(d^n)$ are central. Thus $|\chi(g)|^{nr}=1$, which suffices since $n,r>0$.

For a nonzero smooth representation with unitary central character, compare the scalar actions before and after a smooth twist witnessing essential square integrability. This forces the twist to be unitary on the center. The preceding argument then gives unitarity everywhere. Transport of smooth dual vectors and invariance of coefficient norms remove this twist without an admissibility assumption.

The local splitting gives local compactness of the cover, so the central quotient admits a Haar measure. To see that one exponent works for every such measure, compare the unitary central characters of the normalized representations at a lift of the scalar uniformizer raised to the $n$th power. Its determinant norm differs from one, so `exponent_eq_of_unitaryCentralCharacter` applies.

On the linear side, a Haar measure on the central quotient provides a unitary central character for a square-integrable representation. Conversely, an assigned unitary scalar action is transported along the scalar isomorphism onto the center. Smoothness gives its open kernel. The result then follows from `IsEssentiallySquareIntegrable.isSquareIntegrable_of_unitaryCentralCharacter`.
