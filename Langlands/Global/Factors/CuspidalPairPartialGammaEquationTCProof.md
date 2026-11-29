# The partial Rankin–Selberg functional equation over totally complex fields

`Langlands.Global.cuspidalPairPartialGammaEquationTC` proves
`Langlands.Global.CuspidalPairPartialGammaEquationTCStatement.{u, uQ}`, the
partial equation with integral gamma factors at the exceptional finite places.
The theorem has the statement's exact type. It keeps the nontrivial adelic
character trivial on the rational diagonal, the four cuspidal presentations
with their two contragredient relations, the four inclusions of the
exceptional sets in `S`, and both independent universes.
[Target statement](CuspidalPairPartialGammaEquationTCStatement.md)

## Proof

At a totally complex field the subtype of real places is empty. The private
lemma `noRealPlace` records this, and every real-place binder is discharged
by eliminating an element of the empty subtype.

*Unequal ranks.* For a fixed totally complex field,
`infiniteWhittakerSliceModelAt_of_isTotallyComplex` gives Whittaker slice
models of the two cuspidal presentations, with the adelic character and with
its inverse. `complexUnequalPlaceTests_of_ordinary` combines the complex
ordinary place tests `complexUnequalOrdinaryPlaceTests` with the complex
local functional equation to give ordinary and dual test integrals at each
complex place. `unequalInfiniteWhittakerTest_of_placeData` assembles them into
a product test for the two slices, and `unequalPointwiseOfInfiniteTestsAt`
turns this into pointwise factorization at the field.
`unequalArchimedeanFactorizationAtReduction` integrates the pointwise
factorization, and `UnequalSemilocalArchimedeanReduction.factorization_of_at`
combines it with the local functional equations and the central sign
`archimedeanCentralSign`. This is the premise of
`unequalSemilocalEquationTC_of_factorizationTC`, which gives the unequal-rank
semi-local equation `UnequalSemilocalEquationTCStatement`.

*Equal ranks.* `equalSemilocalEquationTC_of_ordinaryGeneration` derives the
equal-rank semi-local equation from the complex ordinary normalized
generation theorem `complexOrdinaryNormalizedGeneration`.

*Global step.* The reduction `cuspidalPairPartialGammaGlobalTCReduction`
combines the two semi-local equations with the analytic, unfolding, and
ordinary and dual Euler factorization theorems in both rank cases. Its
conclusion is the target statement, with one finite exceptional set `S`
carrying the product of the finite integral gamma factors.

The module `Langlands.Global.Factors.CuspidalPairPoleTCProof` uses this
theorem in its proof of `CuspidalPairPoleTCStatement`.

## Provenance

- J. W. Cogdell, *Analytic theory of L-functions for GL_n* (2004),
  `cogdell-2004-analytic-theory-gln`, SHA-256
  `8117f145869274324b12344dc83fa3289e3bd27c515b8d0d4a0211cd64174944`.
  The global integrals, their ratios to the partial L-functions, and the
  product of the local equations follow the proof of Theorem 4.1, printed
  pp. 219–220 (PDF pp. 222–223).
- H. Jacquet, *Archimedean Rankin–Selberg integrals* (2009),
  `jacquet-2009-archimedean-rankin-selberg`, SHA-256
  `7a11766eadf25fb7452ce7faa193469791796f572fc654c8fe90a8608bb46afe`.
  The complex place tests and the local complex functional equation use
  Theorems 2.1, 2.3, 2.6 and 2.7, author-posted pp. 6, 8, 9 and 10.
