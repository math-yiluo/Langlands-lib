# Mixed Whittaker uniqueness on the cuspidal band completions

`cuspidalBandMixedWhittakerUniqueness` proves the Library proposition
`CuspidalBandMixedWhittakerUniquenessStatement` without hypotheses, at
every value of its universe parameter. For a number field with compact
additive adele quotient, an actual cuspidal operator realization, a
continuous unitary character acting as its central character, a unitary
form computing the determinant-band inner product, and a standard adelic
additive character, the mixed Whittaker functionals on the band-form
Hilbert completion satisfy uniqueness: two such functionals are
proportional when the first is nonzero.

The proof is a single application of two Library theorems:

- `cuspidalBandMixedWhittakerUniquenessFromLocal` (module
  `Langlands.Automorphic.CuspidalBandMixedWhittakerUniqueness`) proves
  `CuspidalBandMixedWhittakerUniquenessFromLocalStatement`, the
  implication from `UnitaryWhittakerMultiplicityOneStatement` to
  `CuspidalBandMixedWhittakerUniquenessStatement` at the same universe.
  It combines the archimedean slice comparison, finite adelic uniqueness
  and density of the original vectors at every compact open level.
- `Langlands.Archimedean.unitaryWhittakerMultiplicityOne` (module
  `Langlands.Representation.Archimedean.UnitaryWhittakerMultiplicityOneProof`)
  proves `UnitaryWhittakerMultiplicityOneStatement`, the Library's
  formulation of Shalika's continuous unitary Whittaker multiplicity one
  for the general linear groups over `ℝ` and `ℂ` (J. A. Shalika, *The
  multiplicity one theorem for GLn*, Ann. of Math. 100 (1974),
  Theorem 3.1), without hypotheses and with a free universe for the
  Hilbert representation space.

Applying the first theorem to the second discharges the local premise and
gives the target proposition. The universe is left implicit, so the
theorem holds at each universe level of the statement.
