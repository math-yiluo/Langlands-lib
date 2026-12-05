# Proof of norm-one approximation by classical cuspidal functions

`Langlands.Global.adelicNormOneClassicalCuspidalDensity` proves
`AdelicNormOneClassicalCuspidalDensityStatement` without hypotheses. Let `G`
be an affine locally finite-type connected reductive group over a number
field `F`, with a supplied smooth relative dimension, a compact subgroup of
`G(F∞)` and a closed matrix embedding of positive size. Let `f` be a
function on `G(𝔸_F)` that is left invariant under `G(F)` and smooth in the
sense of `IsAdelicSmoothFunction`. Suppose all its proper parabolic constant
terms vanish and its archimedean derivative words have uniform height growth.
For each positive error, the theorem gives a function `ψ` satisfying
`IsAutomorphicFunctionOn` for the compact subgroup and the embedding. Its
proper parabolic constant terms vanish and it has the same uniform growth.
The `L²` seminorm of the difference of the restrictions of `f` and `ψ` to
`G(F) \ G(𝔸_F)¹` with quotient Haar measure is smaller than the error.

The proof applies two Library theorems:

- `Langlands.Global.adelicNormOneClassicalCuspidalDensity_of_centerConjugation`,
  in the module `Langlands.Global.AdelicNormOneClassicalCuspidalDensity`,
  proves `AdelicNormOneClassicalCuspidalDensityReductionStatement`. This is
  the implication from `AdelicEnvelopingCenterConjugationStatement` to the
  target statement. Its proof transfers the norm-one restriction of `f` to
  full cuspidal `L²` on the positive rational quotient. It then applies the
  Hilbert density of classical cuspidal functions and returns along a
  measure-preserving identification of the two quotients.
- `Langlands.Automorphic.GroupSchemeFunctions.adelicEnvelopingCenterConjugation`,
  in the module
  `Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof`,
  proves `AdelicEnvelopingCenterConjugationStatement`. The statement says
  that conjugation by the archimedean points fixes every element of the
  center of the enveloping algebra.

The Lean proof is the application of the first theorem to the second. It
holds at every universe level of the statement and uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

The statement is the norm-one density step in the continuous version of
Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995),
I.3.4, p. 46. The Markdown of `AdelicNormOneClassicalCuspidalDensityStatement`
describes its sources.
