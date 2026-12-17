# Orbit maps at sections with finite stabilizer

Let $G$ be a proper group scheme over a scheme $S$, acting on a separated
$S$-scheme $X$. Let $x$ be a section of $X$ over $S$. Assume the pullback
of the scheme of stabilizers along $x$ is finite over $S$.
`FiniteOrbitMapStatement` asserts that the orbit morphism
$$
o_x\colon G\longrightarrow X,\qquad g\longmapsto g\cdot x
$$
is finite and that $o_x^*L$ is ample on $G$ for every ample line bundle $L$
on $X$. Here ampleness is the absolute ampleness of the line bundle.
The stabilizer hypothesis concerns the full group scheme and allows
infinitesimal stabilizers.

This is an auxiliary geometric fact for the projective fibre problem of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 7.5.1,
printed pp. 122–123. In that setting the group is an abelian variety over
an algebraically closed field. The assertion isolates how to obtain ample
line bundles on the group by restricting a hyperplane bundle to the orbits.
It does not assert a cohomological comparison.
