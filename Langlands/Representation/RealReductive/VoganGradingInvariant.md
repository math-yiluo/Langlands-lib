# Detecting fixed vectors in restricted root spaces

`RealReductiveGroup.compactFold` is $x\mapsto x+\theta x$ with values in
the real compact Lie algebra. `ParabolicPair.HasCompactFixedVector` says
that a restricted weight space contains a nonzero real vector annihilated
by the compact Lie algebra of restricted weight zero.

For a minimal pair and a compact type satisfying the grading bound with
both basis index types in universe zero, `hasCompactFixedVector_of_fold`
proves this property if the differential is nonzero on the compact fold
of some real vector in that weight space.

First, for a compact vector $X$ of weight zero, the compact fold of its
derived projection is still of weight zero and belongs to the derived
algebra. Its bracket with a compact $Y$ is twice $[X,Y]$ because the
projection changes $X$ by a central vector. The vanishing result for
derived directions and the representation law thus give zero differential
on $[X,Y]$.

Choose a real linear functional detecting the given nonzero differential
and compose it with the differential and compact fold on the weight
space. The positive involution trace form represents this functional by
a nonzero vector $y$ in the space. The fold commutes with the action of
$X$, so the functional vanishes on every $[X,z]$ with $z$ in the weight
space. The operator $[X,-]$ is skew-adjoint for the trace form and
preserves the space. Taking $z=[X,y]$ gives $[X,y]=0$. This is an internal
argument relating compact differentials to the real restricted root spaces.
