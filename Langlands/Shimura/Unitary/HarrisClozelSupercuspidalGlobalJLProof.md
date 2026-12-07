# Global Jacquet–Langlands for a central division algebra with a supercuspidal component

This module proves two theorems.

- `harrisClozelSupercuspidalGlobalJL` proves
  `HarrisClozelSupercuspidalGlobalJLStatement` (module
  `Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLStatement`): global
  Jacquet–Langlands existence for the Harris division algebra over a CM field, for a
  cuspidal realization whose components at the two division places are square-integrable
  and supercuspidal.
- `divisionAlgebraSupercuspidalGlobalTransfer` is the general transfer `HasGlobalTransfer`.
  It applies to a central division algebra of dimension `(r + 1)²` over a number field with
  compact additive adelic quotient. The algebra is division at two finite places `v ≠ w`
  and split at every other finite place and at the infinite places. The cuspidal
  realization is trivial on the split centre. Its local components are irreducible,
  square-integrable at `v` and `w` and supercuspidal at `v`. Nothing is assumed about
  the component at `w` beyond square-integrability.

## Proof

Module `Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLReductionProof` proves
both conclusions from three hypotheses:
`GroupSchemeL2RestrictedTraceFactorizationStatement`,
`DivisionAlgebraHeckeClassFinitenessStatement` and `JacquetLanglandsCharZeroStatement`
at universes `0, 0, 0`. This module supplies their published proofs:

- `groupSchemeL2RestrictedTraceFactorization` (module
  `Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationProof`);
- `divisionAlgebraHeckeClassFiniteness` (module
  `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessProof`);
- `jacquetLanglandsCharZero.{0, 0, 0}` (module
  `Langlands.JacquetLanglands.CharZeroProof`).

`harrisClozelSupercuspidalGlobalJL` applies `harrisClozelSupercuspidalGlobalJLReduction`,
the proof of `HarrisClozelSupercuspidalGlobalJLReductionStatement`, to these three
theorems. `divisionAlgebraSupercuspidalGlobalTransfer` applies
`divisionAlgebraSupercuspidalGlobalTransfer_of_remaining` to them and passes on its other
arguments unchanged.

The Markdown of the reduction module lists the other published theorems that the
assembly uses. The underlying argument compares simple trace formulas for the matrix group
and for the unit group of the division algebra. The test functions have a supercuspidal
matrix coefficient at one division place and regular elliptic support at the other.

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)* (1991), §3.1, Théorème 3.3(i), p. 108, which Clozel attributes to
Vignéras and to Arthur–Clozel (Theorem B). The Harris statement is the two-place,
supercuspidal case used in the CM application of §5.3, pp. 142–144. The proof does not
follow those sources.
