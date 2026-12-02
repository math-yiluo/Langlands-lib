# Cartan decomposition at a hyperspecial subgroup relative to a split torus of the model (proof)

Module `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanProof` proves

- `Langlands.BruhatTits.Cartan.hyperspecialModelTorusCartan :
  HyperspecialModelTorusCartanStatement.{u}`

at an arbitrary universe `u`, with no added hypothesis. The statement is defined in
`Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement`, whose Markdown explains it
and gives its source: the covering part of Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), Theorem B.5.4.

In words: let `F` be a nonarchimedean local field, `G` a connected reductive group over `F`, and
`M` a model of `G` over `𝒪[F]` whose special fibre is connected reductive, so that
`K = M.integralPoints` is a hyperspecial subgroup of `G(F)`. Let `j : S → M` be a closed
embedding of a split `𝒪[F]`-torus whose special fibre and generic fibre
`i = M.genericTorusMap S j` are maximal split tori. Then every `g ∈ G(F)` is
`g = k₁ · i(s) · k₂` with `k₁, k₂ ∈ K` and `s ∈ S(F)`.

## Proof

The theorem is one application of two results:

- `Langlands.BruhatTits.Cartan.hyperspecialModelTorusCartan_of_centralizer`
  (module `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanReduction`) proves that
  `Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerStatement` implies the
  target. It combines the Cartan decomposition at a special point of the building whose
  norm-one stabilizer is `K`, an integral torus of the model of that point mapped into `M`, and
  the conjugacy of maximal split tori of `M` under `K` (Getz–Hahn, Lemma B.5.3). Its Markdown
  describes the steps.
- `Langlands.GroupScheme.IntegralModel.hyperspecialModelTorusCentralizer`
  (module `Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerProof`) proves
  `HyperspecialModelTorusCentralizerStatement`: every point of `G(F)` centralizing `i` is
  `k · i(s)` with `k ∈ K` and `s ∈ S(F)` (Getz–Hahn, Lemma B.5.2, and Borel, *Automorphic
  L-functions* (1979), 9.5).

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
