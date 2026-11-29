# Linear independence of the characters of `Dˣ` on the regular set

The module `Langlands.JacquetLanglands.DivisionTraceIndependence` proves that
the traces of finitely many pairwise inequivalent irreducible
finite-dimensional smooth representations of the units of a central division
algebra over a nonarchimedean local field of characteristic zero are linearly
independent as functions on the regular elements, together with small
supporting facts.

## Declarations

- `isOpen_setOf_eq_one`: the kernel `{g | ρ g = 1}` of a finite-dimensional
  smooth representation of a topological group is open (it is the
  intersection of the stabilizers of the vectors of a basis, each open by
  smoothness).
- `reducedDegree_eq_of_finrank`: if `Module.finrank F D = n ^ 2` for a central
  division algebra `D`, then the reduced degree `reducedDegree F D` is `n`
  (from `Langlands.CentralSimple.reducedNorm_degree_spec`, which says that the
  dimension is the square of the reduced degree).
- `pos_of_finrank_eq_sq`: in that situation `0 < n`, since the reduced degree
  is positive.
- `hasLocalValue_sum`: local values of distributions (`HasLocalValue`) add up
  in finite linear combinations; the neighbourhood is the intersection of the
  given ones.
- `traceSum_eq_zero_of_forall_isRegular`: a linear combination
  `∑ i, c i * trace ρ_i(g')` of traces of finite-dimensional smooth
  representations of `Dˣ` that vanishes at every regular `g'` vanishes at every
  `g'`. Near any `x`, all `ρ_i` are constant on the open set
  `x · ⋂ i, ker ρ_i`, which contains a regular element by the density of the
  regular set (`exists_isRegular_mem`, module
  `Langlands.JacquetLanglands.DivisionRegularDensity`).
- `coeff_eq_zero_of_traceSum_isRegular`: for pairwise inequivalent irreducible
  finite-dimensional `τ i : SmoothRep ℂ Dˣ`, if `∑ i, c i * trace τ_i(g') = 0`
  at every regular `g'`, then `c = 0`. By the previous item the combination
  vanishes everywhere; each distribution character has the local value
  `trace τ_i(x)` at every `x` (`hasCharacterValue_trace`), so the combination
  of distribution characters has local value `0` everywhere and is `0`
  (`eq_of_hasLocalValue_of_support`, module
  `Langlands.JacquetLanglands.LocalValueComparison`). The linear independence
  of distribution characters of pairwise inequivalent irreducible admissible
  representations (`Langlands.Character.finiteFamilyLinearIndependence`,
  Bernstein–Zelevinsky 1976, Proposition 2.19), after reindexing by `Fin`,
  gives `c = 0`.
- `exists_corresponds_of_finrank`: when `Module.finrank F D = n ^ 2`, every
  regular unit of `D` corresponds to a regular elliptic element of `GL_n(F)`
  (the Library's `exists_corresponds` with `reducedDegree F D = n`).
- `exists_isRegular`: `Dˣ` has a regular element (characteristic zero).
- `coeff_eq_zero_of_traceSum_corresponds`: the independence above, with the
  test points the elements of `Dˣ` that correspond to regular elliptic
  elements of `GL_n(F)`; since every regular element has such a partner, this
  is the same condition.

## Provenance

These are standard facts: characters of inequivalent irreducible
representations are linearly independent, and the regular set of a central
simple algebra is dense. The module gives their proofs in the Library's
setting of local character values. `isOpen_setOf_eq_one` and
`reducedDegree_eq_of_finrank` are elementary.
