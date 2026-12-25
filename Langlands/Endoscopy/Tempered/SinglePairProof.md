# Proof of the reduction for one good pair

The theorem `Langlands.Endoscopy.Tempered.singlePair` proves `SinglePairStatement`. The page of that statement gives its sources and explains its hypotheses. The proof combines `packetReturn` (the module `PacketReturnProof`) with the elementary lemmas below, which live in the namespace `InducedLabels`. The hypothesis $0 < t$ on the number of inserted general linear blocks of $q$ is not used.

## Multiplicity freeness and the labels

`free_of_disjoint` shows that the target packet is multiplicity free. Write $N$ for the counts `A.counts q`. Every target occurrence is the image under `matchOcc` of a pair $(a,b)$ of a residual occurrence $a$ and a summand $b$ of the induction of its class, and `preserves` identifies the target label with the label of $b$. If two such pairs $(a,b)$ and $(c,d)$ have equal target labels, then $a$ and $c$ have the same residual class, since otherwise disjointness of $N$ would forbid equal labels; multiplicity freeness of the residual packet gives $a=c$. Multiplicity freeness of $N$ (the field `free` of `Presentations`) then gives $b=d$.

`Assigned.eq` uses this: for a labeling $\ell$ satisfying `Labels`, the hypothesis `Assigned` supplies a bijection $f$ of the target occurrences that preserves labels and carries $\ell$ to the packet pairing. Since $f(j)$ and $j$ have the same label, multiplicity freeness gives $f(j)=j$, so $\ell$ is the packet pairing. The labeling given by `packetReturn` for $q$ is therefore the packet pairing, and the last clause of `PacketReturnStatement` applies. It gives `Realizes` for every presentation, in particular for $q$ with the counts $N$, the compatibility `R.Compatible x`, and the identity between the packet distribution at `p.component u + sArthur` and the normalized operator value `R.value p u f` for every presentation $p$, word $u$ and test $f$. The sign condition of `B.Paired x` holds for every character of the full component group by `GoodFamily.addChar_sign`, and `B.Presents x` is a hypothesis.

## Representatives vanishing on the second copies

`ZeroOnSecond.word` takes $s$ with `ZeroOnSecond q s` and builds a word $u$ with identity permutation: its residual representative reads $s$ at the residual coordinates `places (.inl j)`, its flip at a good block $j$ is the coordinate of $s$ at the first copy `places (.inr (j, false))`, and its flip at a bad block is $0$. By the definition of `Presentation.component`, the component of $u$ is the zero-padded residual representative plus the flipped generators at the first copies. Evaluating at each kind of coordinate (residual, first copy, second copy) and using injectivity of `places` shows that this component equals $s$; at a second copy both sides vanish by `ZeroOnSecond`.

For a tempered presented key the Arthur element is zero (`PacketTable.sArthur_eq_zero`), so $s$ is the component plus `sArthur`. The hypothesis `Supported R q u` gives the endoscopic value $=$ `R.value q u f` on every supported matching pair, and the all-test identity above gives `R.value q u f` $=$ the packet distribution at $s$. Hence ECR2 holds at every such $s$.

## The remaining representatives

`second_or_central` shows that, when at most one good block is inserted, either $s$ or $s+z$ vanishes on the second copies, where $z$ is the all-ones vector. If $s$ does not, some second coordinate is nonzero, hence equal to $1$ in $\mathbb{Z}/2$; it is the coordinate of the only good block, and adding $z$ makes it $0$.

The private lemma `central` treats a representative $s$ with `¬ZeroOnSecond q s`, given ECR2 at $s+z$. Fix a supported test $f$ at $s$ and a matching pair $h$ at $s$. `CentralMatches` provides a matching pair $k$ at $s+z$ with the same endoscopic value. The support condition carries over to $s+z$: in the even orthogonal case $\det(s+z)=\det(s)+\det(z)=\det(s)$ by the determinant hypothesis, so $s+z$ lies in `plus` exactly when $s$ does. ECR2 at $s+z$ gives the value of $k$ as the packet distribution at $s+z$, and this equals the distribution at $s$ because $z$ maps to zero in the component quotient (`GoodFamily.central_zero`). Together with the previous section this proves `D.ECR2 x`.

## The local intertwining relation

`R.ALIR x` consists of `R.Compatible x` and, for every presentation $p$, word $u$ and test $f$, the all-test identity at $s=$ `p.component u + sArthur` together with the equality of the endoscopic value with `R.value p u f` on supported matching pairs. The last part is ECR2 at $s$ followed by the all-test identity.
