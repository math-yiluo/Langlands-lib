# Weyl orbit expansion of trace characters on regular real Cartans

`exists_regularTraceRepresentative_with_centralGerms` uses trace-class
integrated actions to construct the trace distribution of an
irreducible unitary representation. Its prescribed infinitesimal
character on Harish-Chandra vectors determines its eigenvalues in
the distribution pairing. The resulting smooth regular
representative and its local central equations come from tests
supported on the regular locus.

`HasCartanSliceExpansion` expresses the normalization by the Cartan
denominator as a sum of exponentials in the translated exponential
coordinates. The initial factors in the denominator are the
eigenvalues of the adjoint action of the base point on the sorted
weight basis. The rates are the restrictions of the complex Weyl
translates of the given linear form.

`hasCartanSliceExpansion_of_regularEigenfunctionGerms` takes a regular
parameter with Weyl translates indexed without repeats. Evaluation of
the central symbol gives the Verma scalar at the parameter less the
positive-root half sum. The slice adjoint identities and surjectivity
onto the invariant symbols reduce the proof to
`exists_sum_exp_of_cartanRadialEquations`. This applies on each open
preconnected regular chamber to the same representative when it has
the required central scalars there.

The expansion follows the radial-equation method of Harish-Chandra,
*Discrete series for semisimple Lie groups I* (1965), §12. Here the
distribution equations give local smooth test germs and the exponential
chart supplies the slice and its adjoint eigenvalues.
