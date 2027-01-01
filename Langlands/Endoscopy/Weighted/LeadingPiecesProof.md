# The two leading position expansions from tame common models

The theorem `leadingPieces` proves `LeadingPiecesStatement` (module
`LeadingPieces`). The two weighted orbital integrals of an invariant test
expand over the same finite list of positions. At each position they use
the same test on the centralizer grade and have equal fixer masses.
This is the position expansion in Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, §6.9, pp. 1805–1807,
as described in `LeadingPairedPositions`.

## `leadingPieces_of_tamePositions`

The proof follows the construction in `leadingPieces_of_positions` (module
`LeadingPairedPositions`). Admissibility lets us apply the tame version of
the common model theorem. Only the volume comparison of the height law is
needed, and `Inherited.At.volume_eq` proves it directly.

1. The special base points of the two leading centralizer charts give maximal
   split apartments by `Chart.Special.maxApartment`. With these, `LeadingPositionsStatement`
   supplies a finite list of positions `w i`, group representatives `p i`,
   `p' i` in the two fields and common grade maps `τ i`, with disjoint double
   coset coverings of the lattice supports.
2. Restriction of the transport (`Transport.Restricts.position`) makes each
   `w i` admissible for the centralizer transport `u` at depth `d`.
3. An admissible position has root values with denominators prime to the
   residue characteristic on every subsystem (`Transport.Admissible.tame_roots`).
   So `tameCommonModel` (module `FacetTameModelAssembly`) applies at `w i` and gives a common residual
   model `M i` of the two centralizer charts. Its two full fixers
   (`CommonModel.leftAt`, `CommonModel.rightAt`) are the compact positions
   `D₀ i` and `D₀' i`.
4. `Aligned.sum_positions` (module `LeadingPullback`), applied in each field
   with `leadingTestPullback` (module `LeadingTestProof`), `positionLie`
   (module `PositionLieProof`) and the convergence
   `LeadingInput.converges`, gives the integrability of each product integrand
   and the two finite expansions with the coefficient
   `leadingMultiplier (Nat.card k) R d Z` divided by the fixer volume. In both
   fields the test at index `i` is `leadingTest (τ i) (L.gradePoint (D₀ i)) φ` because
   the leading grade point is `(Z, 0)` in each field.
5. `finiteGrade` proves that `u.grade (w i) d` is finite. The two fixers
   at `w i` reduce to the same residual group. Together with the position
   conditions at the base and at `w i`, this lets `Inherited.At.volume_eq`
   (module `FacetVolumeFactor`) identify their volumes, each measured with
   its own special compact of mass one.

## `leadingPieces`

The theorem `leadingPositionsStatement` (module `LeadingPositionsProof`)
supplies the common lists required by `leadingPieces_of_tamePositions`.
Applying the latter gives both expansions without assuming equality of
the remaining weighted integrals in the two fields.
