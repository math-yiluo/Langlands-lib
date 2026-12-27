# The two cuspidal subspaces for a family of restrictions

Mœglin–Waldspurger, vol. 1, I.5.2 (3), pp. 122–123 and I.5.5 (2),
p. 130, compare the localization of the global cuspidal subspace with
the kernel of all proper local restrictions. This module derives the
comparison for an orbital quotient under explicit chamber hypotheses.

`ProperRestrictions p` collects [restrictions](ArchInduction.md) with
one ambient class parameter and possibly different lower spaces and
parameters. The choice of the proper restrictions is part of the data.
For each restriction `R`, `R.indices` consists of the ambient rows that
occur with nonzero scalar in an identity with a regular lower row.
`Restriction.eq_zero_iff` shows that these rows detect the kernel.
In one direction cancel the scalar. Conversely, if the indicated rows
vanish, the restriction formula gives vanishing on the regular lower
locus, including rows with zero scalar. Apply the detection hypothesis
at the singleton parameter of each lower row. The resulting vanishing
in a neighborhood includes the row itself. The lower quotient is
determined by all its evaluations, so the restriction is zero.

For a family $R$ write $C$ for `R.cusp`, the intersection of the
restriction kernels. Consequently $C$ is defined by vanishing on the
union of the indicated sets of indices. For sets of lower parameters
$Y_j$, `R.localCusp Y` is the intersection $L$ of the preimages of
the lower germ kernels. It contains $C$. If all parameter sets are
finite and the upward maps carry $Y_j$ into the ambient set $X$,
`Restriction.kernel` gives $K_X\subseteq L$ for the germ kernel on
the ambient fiber over $X$.

`LowerRays` asks for a [bounded inversion](RayInversion.md) on each
chart direction outside the elliptic pieces, in terms of regular rows
of the restrictions approaching their respective lower supports.
For $x\in L$ all these lower rays have zero Taylor coefficients. The
inversion gives `FlatOutside` by propagation of flatness.

`ProperRestrictions.localized` now obtains $C+K_X=L$ by the
[elliptic matching argument](ChamberCuspidal.md). It assumes an atlas
and smooth parameter for the ambient fiber, continuity on the stage of
the indicated ambient evaluations, `LowerRays`, agreement of normalized
elliptic expansions whenever the remaining directions are flat, and
lifts in $C$ of the equivariant homogeneous polynomials. The statement
does not establish these geometric inputs for a particular triplet.
