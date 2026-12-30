# The outer coset of a Levi mark

In Arthur, *On the transfer of distributions. Weighted orbital integrals*,
Lemma 9.2, pp. 91–94, the two enumerations in the comparison of (9.14)
use the automorphisms of an endoscopic pair. The flag side groups Levis
first under the Weyl group of the ambient endoscopic group and then under
its outer group. See also *A stable trace formula I*, Lemma 10.2,
pp. 133–134. This module relates the cosets in `GlobalPairOrbits` to
conjugacy of the embedded Levi marks used in that count.

Fix one extension class $g$ of the chosen global Levi mark $m$. Let $A$
be the automorphism group of the chosen ambient datum and $K$ its outer
kernel. By `fixed_by_aut`, every automorphism fixes the ambient mark.
Indeed, conjugation preserves the subgroup and takes the semisimple element
to a central multiple. It therefore preserves the central coset, with the
reverse inclusion obtained by the inverse automorphism. Consequently the
image of the simultaneous stabilizer in $A$ consists of the automorphisms
fixing $m$. By `mem_forget_range`, its image in $A/K$ is the range of
`forget`.

Thus if $x,y\in A$, their points in the outer orbit agree precisely when
$y^{-1}x$ agrees modulo $K$ with an automorphism $t$ fixing $m$.
Then $k=ytx^{-1}$ belongs to $K$ and takes $xm$ to $ym$. Conversely,
such a $k$ yields $t=y^{-1}kx$. This proves `coset_eq`.

## From geometric marks to flags

`WeylData.LeviMarks` takes the Levis in the indicated outer orbit, indexed
injectively in the flag space. It requires actual automorphisms representing
their marks, with identity at the base point. The geometric inputs are that
Weyl conjugacy is exactly conjugacy of these marks by $K$, and that every
ambient automorphism permutes the indices compatibly with the marks up to
$K$. No multiplicative choice of the permutations is required.

`LeviMarks.flag` projects each index to the coset of its representative.
By `same`, the fibres are the Weyl orbits. Every outer element lifts through
the quotient to an automorphism, so the geometric transport law and
`coset_eq` give a permutation over that outer element. Finally, all these
cosets lie in the marked outer orbit. Hence `range_flag` identifies the
range of the flag action with the full range of the given indexing.
