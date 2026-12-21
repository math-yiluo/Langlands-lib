# Detecting nonsplitting on the original GL representations

Let $0\to X\xrightarrow{i}Y\to Z\to0$ be an `Original` sequence. In
particular the ends are irreducible and every endomorphism of $Y$ is scalar.
Suppose $0\to U\xrightarrow{a}V\to W\to0$ is another short exact sequence
and, in some common degree $k$, the ordinary matrix cut quotients of $U,V$
are isomorphic to $X,Y$ respectively. Then `Original.extensionOfReturn`
gives a nonsplit `MixedTransition.Extension` with the specified maps of the
second sequence. No comparison on $W$ is needed.

This is an elementary criterion for the sequences of AGIKMS, Proposition
4.5.2 (printed pp. 94–95). By `terminalMap_comp` and `terminalMap_id`, a
retraction of $a$ would induce a retraction on the two cut quotients.
`DualAt.retract` conjugates these maps by the given isomorphisms. The same
calculation in both directions gives `DualAt.sourceEquiv` for changing models.

To prove `Original.no_retract`, suppose $rj=1_X$ for intertwiners
$j:X\to Y$ and $r:Y\to X$. The original sequence is nonsplit by
`Original.extension`, so $ri$ must vanish. Indeed, a nonzero endomorphism
of the irreducible $X$ would be invertible and $(ri)^{-1}r$ would retract
$i$. Now the scalar endomorphism $jr$ of $Y$ kills the nonzero image of
$i$, forcing this scalar to be zero. This contradicts $rj=1_X$ since $X$
is nonzero. The argument allows $j$ to be unrelated to $i$.
