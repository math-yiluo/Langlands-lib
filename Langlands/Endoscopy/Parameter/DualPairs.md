# Counting conjugate-dual pairs

AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §4.1, pp. 80–81, defines $r(\psi)$ by labeling the irreducible constituents of the infinitesimal Weil parameter. Here the input is the multiset $M$ of classes, with an involution $D$ representing conjugate duality. The argument works on any type of labels. The representation-theoretic identification of this multiset and its invariance under $D$ are separate inputs.

`Labeling D M L S` means that $M=L+D(L)+S$ as multisets and that the elements of $S$ are distinct fixed points of $D$. Repetitions in $L$ are allowed, including fixed points. For an invariant multiset, `exists_labeling` constructs such a labeling by strong induction. After removing $a$, if $D(a)$ is still present, remove it as well, recurse on the invariant remainder, and add $a$ to $L$. Otherwise invariance forces $D(a)=a$, and $a$ can be added to $S$ after recursion since no copy remains.

`residual D M` is the set of fixed points of odd multiplicity in $M$. In any labeling, a fixed point occurs equally often in $L$ and $D(L)$, and at most once in $S$. Thus `Labeling.residual_eq` identifies the residual set, with multiplicities one, with $S$. Counting the three parts gives `Labeling.pairCount_eq`,

$$\mathrm{pairCount}(D,M)=\frac{|M|-|\mathrm{residual}(D,M)|}{2}=|L|.$$

This proves independence of the choice of labeling for a given multiset. The definition uses natural number division, exact in the invariant case. Finally `pairCount_add` extends a labeling to show that adding any multiset $P$ together with $D(P)$ increases the count by $|P|$.
