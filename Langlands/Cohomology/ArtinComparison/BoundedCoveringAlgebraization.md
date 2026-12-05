# Algebraization of bounded covering algebras from proper GAGA

The structure `BoundedCoveringAlgebraization` packages a finite étale
scheme over the base with an identification of its complex points with
the given covering, commuting with the projections.

The theorem `nonempty_boundedCoveringAlgebraization_of_properGAGA` constructs
this algebraization under `ProperFiniteLocallyFreeGAGAStatement`. Local
freeness of the bounded holomorphic functions gives a finite locally free
analytic algebra on the proper ambient scheme. Applying GAGA produces a
finite flat algebraization, which remains finite flat after pullback to
the open covering locus. The comparison identifies the algebraic fibres
at complex points with the algebras of functions on the finite covering
fibres. The split rational fibre criterion then makes the pullback
étale. Its complex points are a local homeomorphism by `classicalSiteMap`,
so `boundedCoveringHomeomorph` identifies them with the covering.

This is the algebraization step in SGA 1, Exposé XII, Théorème 5.1,
step c), using Théorème 4.4 and Corollaire 4.6 for the proper GAGA
input. The theorem
`locallyFreeBoundedFunctionsAlgebraization_of_properGAGA` specializes the
construction to the strict normal crossings complement statement.
