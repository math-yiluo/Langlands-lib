# Tame orbital matching for powers of compact characters

`KPCompactPowerMatchStatement` extends the orbital argument of
`KPAffineGenericMatch` to a compact subgroup $J$ inside the pro-unipotent
Iwahori radical. Work over a characteristic zero nonarchimedean local field
containing a primitive $n$th root of unity, with $|n|=1$. The two character
tests $f,l$ on $J$ are extended by zero, have vanishing constant terms, and
satisfy $l=f^n$ on $J$. The cocycle has the indicated Hilbert torus formula.
The compact open subgroup $S$ of the cover is the set of $n$th powers above
the radical and projects injectively.

The linear test is `EllipticTrace.rootSum`, given at $x$ by
$\sum_{a\in\mu_n}l(ax)$. The covering function in `KPStarOrbitalMatch` is
the unnormalized coefficient sum of the pullback of $f$ restricted to $S$.

`kpCompactPowerMatch` uses the following argument. The tame power bijection
on the radical restricts to a bijection on $J$ by compactness and convergence
of iterated residue characteristic powers. Hence $l(x)=f(x^n)$ throughout
the radical. If $x^n$ is regular elliptic and belongs to the radical, exactly
one scalar translate of $x$ belongs there. Its star belongs to $S$, the
Weyl factors agree, and injectivity eliminates the other coefficient terms.
If the power lies outside, both sides vanish. Conjugating this calculation
and integrating gives the elliptic match.

For regular nonelliptic powers, `kpAffinePullback.orbit_sum` reduces the
covering integral to a multiple of the ordinary one at the power after
transport of the centralizer measure. This vanishes by cuspidality. The root
sum retains vanishing constant terms by translation and addition, so its
orbital integral vanishes as well.
