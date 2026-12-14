# Split directions on coroot lines in split rank at most one

For a parabolic pair $P$, `ParabolicPair.HasSplitCorootLines P H` means that
$H$ is a split Cartan of the complex Lie algebra containing `P.regularComplex`
and that every nonzero element of the split part of $P$ complexifies to a
real multiple of a normalized coroot in $H$. The theorem
`HasSplitCorootLines.image` gives the same description of each such image in
another Cartan under a complex Lie automorphism carrying $H$ to that Cartan.
It uses `IsNormalizedCoroot.map` on the induced linear equivalence.

`ParabolicPair.exists_hasSplitCorootLines` constructs such an $H$ under the
split rank bound of one and the existence of a compact Cartan. Extend the
abelian dagger-stable split part to a theta-stable real Cartan $t$ and take
its complexification. This contains the complexified regular element of $P$.

Given a nonzero split vector $X$, its membership in $t\cap\mathfrak p$
excludes compactness of $t$. By `exists_realCartanRoot_of_not_compact` we
can choose a real root and then a normalized real root triple. Its coroot
lies in $t\cap\mathfrak p$ by dagger symmetry and is nonzero since the root
evaluates to two. The compact Cartan forces the split centre to vanish, so
the relative split rank bound gives $\dim(t\cap\mathfrak p)\leq 1$.
Consequently $X$ is a real multiple of that coroot. The lemma
`RealCartanRootTriple.normalized_complexCartanOne` verifies normalization
after complexification using the opposite root vectors and their bracket,
as in the calculation of `RealCartanRootTriple.normalized_sliceCoroot`.
