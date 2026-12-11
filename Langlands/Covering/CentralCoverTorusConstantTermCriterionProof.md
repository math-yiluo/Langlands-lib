# The constant-term criterion for split torus Eisenstein series on finite central coverings

The module `Langlands.Covering.CentralCoverTorusConstantTermCriterionProof` proves
`coverTorusConstantTermCriterion : CoverTorusConstantTermCriterionStatement.{u, v}`. The
statement is in `Langlands.Covering.CentralCoverTorusIntertwiningSingularities`. Take split torus
inducing data on a finite central covering `π : E → G(𝔸_F)` of a connected reductive group over a
number field, and a compact-finite section `φ`. Take a continuation `E'` of its Eisenstein series
in the Fréchet form `IsCoverEisensteinFrechetContinuation`. Take a set `D` of parameters, open and
dense in every linear coordinate system, on which the intertwining operators of `φ` continue
holomorphically. Then the Eisenstein series of `φ` has a continuation `E''` that is holomorphic
on `D`, with values smooth automorphic functions there (`IsCoverSmoothEisensteinContinuationOn`).

## Mathematical origin

Mœglin and Waldspurger, *Spectral decomposition and Eisenstein series* (Cambridge Tracts in
Mathematics 113, 1995), IV.1.9, printed p. 140, prove the corresponding holomorphy statement for
linear groups. Their argument combines the constant-term formula of II.1.7 (i), printed
pp. 91–93, continued by IV.1.9 (c), with the detection of automorphic forms by their constant
terms along parabolic subgroups, I.3.4, printed p. 45. The coverings follow their I.1.1 and
I.1.3, printed pp. 2–4. The page of `Langlands.Covering.CentralCoverTorusIntertwiningSingularities`
describes this argument and its normalizations on coverings.

## Lean proof

The proof is a single term with three parts.

1. `coverTorusConstantTermDetectionReduction`
   (`Langlands.Covering.CentralCoverTorusConstantTermDetectionReduction`) proves
   `CoverEisensteinMeromorphicContinuationStatement → CoverTorusConstantTermDetectionStatement`.
   Applied to `coverEisensteinMeromorphicContinuation`
   (`Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation`), it gives detection by the
   constant term along `P`. Detection says that a finite combination of line jets of a local
   regularization of a continued Eisenstein series vanishes when its constant term along `P`
   vanishes. `coverEisensteinMeromorphicContinuation` is Bernstein–Lapid, Theorem 2.3 (1), in the
   Fréchet form of the corollary of §8.6, on finite central coverings.
2. `coverTorusContinuedConstantTerm`
   (`Langlands.Covering.CentralCoverTorusContinuedConstantTermProof`) proves
   `CoverTorusContinuedConstantTermStatement`. This is the continued constant term along `P`: it is
   the sum, over Weyl conjugations, of the continued intertwining operators of `φ` multiplied by
   the matching height powers.
3. `coverTorusConstantTermCriterionReduction`
   (`Langlands.Covering.CentralCoverTorusConstantTermCriterionReduction`) proves
   `CoverTorusConstantTermDetectionStatement → CoverTorusContinuedConstantTermStatement →
   CoverTorusConstantTermCriterionStatement`, and it is applied to the results of parts 1 and 2.
