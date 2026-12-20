# Compact realization at a marked occurrence

AGIKMS, Theorem 6.5.1 (pp. 114–118), uses the same maximal induction and
the same sorted standard induction for the operator comparison and the
calculation on the chosen summand. `StarCompact` records how the compact
series at zero are related to these inductions. The two normalized parts
are pulled back from product coordinates. An additional isomorphism $j$
identifies the specified maximal induction with the binary packet model
and intertwines the specified operator with the packet operator there.

Write $a$ for the inverse source identification on the sorted induction
and $z=L^{-1}j$ for the comparison with the compact maximal induction,
where $L$ is the maximal source identification. `StarCompact.column`
uses the original two intermediate inductions, precomposes reordering
with $a$, postcomposes the quotient with $z^{-1}$ and precomposes the
inclusion with $z$. Thus applying $z$ to the vertical composite cancels
the inverse on the quotient. The top identity follows from the sorted
normalized part by transport of its inducing extension. The equation
$Lz=j$ gives the packet identity. In particular none of these three
comparisons requires the scalar equation of Corollary 6.5.2.

`StarCompact.paths` constructs `StarPaths` from these comparisons and the
following additional inputs.

* The parameter has the residual dualities, the principal GL image and
  a nonzero weight on the marked inducing class.
* The packet model has the reflection trace identity. The maximal map at
  zero is injective in the compact picture. The quotient slices use the
  standard GL projection on one factor and a common residual projection
  on the other.
* The diagram regularity implication, admissibility of the intermediate
  spaces and holomorphy of the six arrows give regularity of the paths.
  The upper line, the convergent regular reordering with its coordinates,
  and the comparison of integrals with the common lift are supplied for
  this same diagram.

The construction transports injectivity to the binary model and uses
`WeylDiagram.pairedModels` for both quotient formulas and the full
extension. `StarCompact.marked` uses the very same column and sorted
decomposition in a `StarColumn` when given the action on the exponent
pieces and middle factor, the Jacquet and reordering data, and equality
of Jordan–Hölder factors. Its `maps` are definitionally the ones used by
`StarCompact.paths`. These are conditional constructions. Existence of
the classical inducing data and the analytic inputs is separate.
