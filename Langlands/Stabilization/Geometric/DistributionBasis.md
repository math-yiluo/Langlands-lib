# Geometric distribution bases at a finite set of places

This is the coordinate structure used in James Arthur, *A stable trace formula
I. General expansions*, §1, pp. 16–19, §2, p. 30, §4, p. 56, and §5,
pp. 73–76 and 78. It separates the choice of distribution spaces and bases
from the linear algebra of transfer.

For a central character $\zeta$ and a finite set $V$ containing the
archimedean places, `GeometricTests` specifies a complex subspace of
functions on $G_V^Z$ transforming by $\zeta_V^{-1}$. It includes the
membership of the central translates of the identity in the height domain.
The topology on `Z.Domain V` is the disjoint union of the component
subspace topologies from the local products. We take the closure of the
nonzero locus there before forgetting the height restriction.

`SS` consists of semisimple conjugacy classes over $F_V$ modulo the common
central torus. For each such class `stablePart` collects classes with
geometrically conjugate lifts at every place. The lifts range over the
actual classes, allowing central translation by $Z(F_V)$. `Part` indexes
the resulting sets. `SupportedOver` requires a distribution to vanish on
tests with support disjoint from a specified finite union of orbits with
the given semisimple class. This allows derivatives supported on an orbit.

In `DistributionBasis`, each part $p$ carries a specified subspace $U_p$
of the algebraic dual of the test space and two bases $A_p,B_p$. The
disjoint unions of their index types give $\Gamma$ and $\Delta^{\mathcal E}$.
Every invariant basis element has its own rational semisimple class in
the part and satisfies the corresponding support bound. The embedding
`orbital` picks out $\Gamma_{\rm orb}$ with the support condition on the
single orbit. Within it `Γell` uses the global elliptic and boundedness
condition of `OrbitalClasses`. The identity semisimple class singles out
`Γunip` in the **full** invariant basis, so nonorbital elements are allowed.

`invariant` and `endoscopic` give the two linear forms on tests. `Δ` is
the subset of $\Delta^{\mathcal E}$ that annihilates the specified
subspace of stably null tests. The separate condition `StableSpan` says
that in each part these elements span precisely the stable subspace.
`transfer` takes the $A_p$ coordinates of a $B_p$ vector and `inverse`
takes the $B_p$ coordinates of an $A_p$ vector. Both rows extend by zero
to the full disjoint union. Each row has finite support even when the
part has an infinite basis.

This construction is relative to the test space, stably null subspace,
distribution spaces, and choice of normalized orbital vectors. Their
analytic characterization, existence, orbital integral normalization,
and identification of the second basis with endoscopic transfers require
additional input.
