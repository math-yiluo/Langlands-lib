# Semisimple parameters from matrix traces

Let $K$ be a field of characteristic zero with a ring topology. Let $C$
be a reductive component over $K$. For a family of algebraic matrix
representations $\rho_j$ of $C$, `orbitalTraces` is the map

$$
x\longmapsto (\operatorname{tr}(\rho_j(x)))_{j\in J}\in K^J.
$$

`OrbitalTraceParameterStatement` asserts continuity for the local point
topology and the product topology, equality on geometric conjugacy
classes, and equality of the values on $x$ and its semisimple part
whenever `HasSemisimplePart` holds. It also gives invariance under
rational conjugation and under left translation by any element in the
common kernel of the representations.

This provides concrete parameters for localizing the germ comparisons
of Arthur, *A stable trace formula III*, §3, (3.4) and (3.7). Regular
class functions are continuous here by continuity of matrix entries,
and trace characters are insensitive to commuting unipotent factors.
If the representations kill the prescribed central subgroup, the same
parameters can be used to cut tests with central character. An arbitrary
family of traces need not distinguish different semisimple classes.
The assertion concerns the resulting fibers, with no separation claim.
