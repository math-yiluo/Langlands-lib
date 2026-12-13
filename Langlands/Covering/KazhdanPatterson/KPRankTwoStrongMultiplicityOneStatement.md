# Strong multiplicity one and multiplicity one for the rank-two cover

`Langlands.KazhdanPatterson.KPRankTwoStrongMultiplicityOneStatement`
states the global implication used to pass from common genuine local
components to equality in the discrete spectrum. This file gives the
statement only.

## Hypotheses and conclusion

Take the twist-zero cover of $\mathrm{GL}_2$ of degree $n$ over a number
field $K$ containing a primitive $n$-th root of unity. Keep the compactness,
Steinberg kernel, torus, local splitting, Hilbert symbol and topology
hypotheses of `KPRankTwoLiftRigidityStatement`. Use a nonzero finite right
invariant measure on the same quotient by the lifted split centre and
rational points. Fix a faithful character of the coefficient group.

Let $V$ and $V'$ be closed irreducible invariant subspaces in the genuine
part of this $L^2$. Outside a finite set of finite places, assume there is
one irreducible admissible representation of the twisted local cover for
which both subspaces are isotypic. The local topology must come from
splitting data and agree with that of the adelic factor via the specified
identification. Isotypicity means that a nonzero intertwining map into
the subspace exists and that the images of all such maps have dense span
there. The conclusion is $V'=V$ as submodules. There is no assumption of
a linear lift, local or global.

## Relation to the source

Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, Invent.
Math. 57 (1980), 119–182, §5.3, Corollary (a) and its explanation on
p. 180 (PDF p. 62), gives strong multiplicity one and multiplicity one
on the sum of the cuspidal and residual spectra for a fixed central
character. The former identifies the global representations from
agreement almost everywhere, and the latter gives uniqueness of the
copy inside that space.

This internal version uses the Library's Hilbert subspaces and local
isotypicity in `KPAdelicDiscreteSpectrum`. Applying the source requires
identifying their discrete spectrum and local components with those in
the corollary. It also requires showing agreement of central characters
from agreement of components almost everywhere, since here only the
character of the finite kernel is fixed. These comparisons are part of
the assertion. This isolates the global issue in
`KPRankTwoLiftRigidityStatement` from the local question of determining
a genuine component from a linear lift.

Source `flicker-1980-covering-groups-gl2`, SHA-256
`ae4892286494572ea18a512b802c66f7d83af68c1e3dd603d7283e6e63a35d3b`.
