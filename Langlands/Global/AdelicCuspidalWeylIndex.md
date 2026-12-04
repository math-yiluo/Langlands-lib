# Weyl indices for the cuspidal pairing

`LeviMatchingWeylIndex` is the set of relative Weyl elements whose
inverse carries the simple roots of the target Levi onto the simple
roots of the source Levi. The equivalence
`StandardBruhatConstantTermData.equalLeviIndexEquivMatchingRoots`
identifies that set with the minimal Weyl double-coset representatives
for which both Bruhat intersections are the whole parabolic.

The forward implication is the full-endpoint characterization of the
Bruhat data. In the reverse direction, matching the two simple-root
sets gives positivity on both sets. The Coxeter length criterion
therefore gives double-coset minimality. The same full-endpoint
characterization then recovers both intersection equalities. The
equivalence preserves the underlying Weyl element.

This is the indexing of the Weyl sum for cuspidal inducing and test data
in the convergent-contour pairing of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §II.1, pp. 645–647
(`moeglin-waldspurger-1989-residual-spectrum`). The Bruhat indexing
and full-endpoint criterion use the actual standard parabolic family.
