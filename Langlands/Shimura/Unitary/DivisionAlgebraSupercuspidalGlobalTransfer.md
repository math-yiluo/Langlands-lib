# Global transfer to a central division algebra with a supercuspidal division component

`divisionAlgebraSupercuspidalGlobalTransfer_of_prerequisites` proves the global
transfer `HasGlobalTransfer` (module
`Langlands.Shimura.Unitary.HarrisClozelSpectralTransfer`) in the following setting.

- `E` is a number field whose additive adelic quotient is compact.
- `A` is a finite-dimensional central `E`-algebra of dimension `(r + 1)²` in which
  every nonzero element is a unit.
- `v ≠ w` are finite places of `E`. `A` is a division algebra at both
  (`IsDivisionAt`). At every other finite place it is split (`IsSplitAt`).
- `A` is split at the infinite places: the infinite adele ring tensored with `A` is
  isomorphic to the matrix algebra of size `r + 1` over it (hypothesis `hsInf`).
- `S` is a cuspidal realization of `GL_{r+1}` over `E`, trivial on the split centre.
  It has a unitary central character and a unitary form that computes the band inner
  product.
- The presentation `P` of `S` has irreducible local components at every finite
  place. Its components at `v` and `w` are square-integrable, and its component at
  `v` is supercuspidal.

`hDG` (the unit group of `A` is connected reductive) and `hCST` (the split torus
character statement) fix the canonical action on the quotient `L²` of the unit
group of `A`. The conclusion gives one closed irreducible subrepresentation `T` of
that `L²`. At `v` and `w` it contains a local Jacquet–Langlands partner of the
component of `P`. At every other finite place it contains a representation that
matches that component in a matrix chart. It has an archimedean constituent in
common with the band completion of `S`.

The theorem takes these statements as hypotheses, in order:

- `DivisionAlgebraCuspidalRangeProductTraceComparisonStatement`;
- `DivisionAlgebraUnitsCompactQuotientStatement`;
- `GroupSchemeCompactQuotientL2DecompositionStatement`;
- `GroupSchemeL2RestrictedTraceFactorizationStatement`;
- `GeneralLinearDiscreteCuspidalHeckeIsolationStatement`;
- `DivisionAlgebraHeckeClassFinitenessStatement`;
- `ArchimedeanUnitaryTraceClassStatement`;
- `ArchimedeanUnitaryCharacterSeparationStatement`;
- `JacquetLanglandsCharZeroStatement`;
- `JacquetLanglandsMatchingTraceStatement`;
- `SupercuspidalCoefficientDivisionMatchingStatement`.

## Proof

`A` is nontrivial because its dimension is positive. The completed algebras of `A` at
`v` and `w` are division rings (`completedDivisionRing`) and central over the
completions (`completedAlgebra_isCentral`). Their dimension is `(r + 1)²` by
`Module.finrank_baseChange`. They carry the module topology over the local fields.
Their unit groups carry the Borel structure and a Haar measure. The product trace
comparison on the cuspidal range then gives a division algebra trace datum with
cuspidal matching traces (`exists_cuspidalDivisionAlgebraTraceData`). This step uses
the splitting of `A` at the finite places other than `v` and `w` and at the infinite
places. `transfer_of_cuspidalMatchingTraces` (module
`Langlands.Shimura.Unitary.HarrisClozelCuspidalTransfer`) concludes.

## Source

The existence of the global transfer to a central division algebra is asserted in
Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)* (1991), §3.1, Théorème 3.3(i), p. 108, which Clozel attributes to
Vignéras and to the trace formula comparison of Arthur–Clozel (Theorem B). The proof
here does not follow those sources. It compares the simple trace formulas for
`GL_{r+1}` and for the unit group of `A` with test functions that are supported on the
regular elliptic set at `w`. At `v` they are linear combinations of central translates
of the determinant cutoff of a supercuspidal matrix coefficient, matched on the division
side by the same combinations of a nonzero multiple of the reduced-norm cutoff of a
coefficient of its partner. The combination is chosen so that its division trace vanishes
on the components at `v` of the finitely many relevant division summands that are not
equivalent to the partner (`exists_supercuspidalMatchingSelection`). Under these conditions the trace
formula is simple (Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales
simples p-adiques*, 1984, Introduction §e, p. 35). The local matching of orbital
integrals and characters is that of the same work, Introduction §g (pp. 36–37) and
§B.2.a (p. 83).
`HarrisClozelSupercuspidalGlobalJLStatement` is the special case in which `E` is a
CM field, `A` carries an involution of the second kind and `w` is the conjugate of
`v`. There splitting at the infinite places holds because `E` is totally complex.
