# Distributions with common local values

On a locally compact, Hausdorff, totally disconnected space `X`:

- `eq_of_clopen_cover`: if two distributions agree on the test functions
  supported in each member of a finite family of clopen sets, they agree on every
  test function supported in the union. The proof is by induction on the family,
  cutting a test function `g` into `1_V · g` and `1_{X∖V} · g` with the Library's
  `HarmonicAnalysis.Distribution.multiplyTest` and `LocallyConstant.charFn`.
- `eq_of_hasLocalValue_of_support`: if at every point where the test function
  `f` is nonzero the two distributions have a common local value
  (`HasLocalValue`, `Langlands.JacquetLanglands.LocalCharacter`), they agree on
  `f`. Each such point has a clopen neighbourhood on which both distributions are
  the same multiple of the measure; finitely many cover the compact support of
  `f`.

This is the elementary partition-of-unity step used when character values are
compared pointwise; the same refinement to clopen covers appears in the
Library's `HarmonicAnalysis.Distribution.exists_locallyIntegrableDensity_of_locally`.
