# Poles and vertical-strip bounds of completed cuspidal pair L-functions

`Langlands.Global.CuspidalPairPoles.cuspidalPairPole` proves
`Langlands.Global.CuspidalPairPoleStatement.{u, uQ}`, with all hypotheses of the
statement and in both universes. The proposition supplies the finite factor data
and archimedean parameters. For each prescribed choice of factors it gives a
completed L-function with at most simple poles at \(0\) and \(1\), with poles
there exactly for an equal-rank contragredient pair. It gives boundedness on
each vertical strip outside discs of positive radius about the two points.
[Target statement](CuspidalPairPoleStatement.md)

The proof follows the route of Cogdell's Theorems 4.1 and 4.2 through global
Rankin–Selberg integrals, with Jacquet's archimedean local theory at the real
and complex places. The Lean proof is one application of
`cuspidalPairPoleFactorizationInputs` to three Library theorems:
`RankinSelbergGlobal.archimedeanFactorization`,
`RankinSelbergGlobal.realOrdinaryNormalizedContinuation` and
`RankinSelbergGlobal.realOrdinaryNormalizedGeneration`.

## Proof

`archimedeanFactorization` is the factorization of the partial global integrals
into the local integrals at the exceptional finite places and at infinity, in
unequal and in equal ranks. Its proof uses the infinite Whittaker slice
comparison, the real-place functional equations, and ordinary nonzero tests
at the real and complex places in both rank ranges. The local functional
equations transfer the nonvanishing to the dual integrals.
[Archimedean factorization](../RankinSelberg/ArchimedeanFactorizationProof.md)

`cuspidalPairPoleFactorizationInputs` uses this factorization and the
local functional equations to obtain the completed global functional equation
and the existence of the factor data. The continuation is constructed for each
certified choice of finite factors and archimedean parameters.
`realOrdinaryNormalizedContinuation` and its complex counterpart supply the
entire ordinary normalizations for the equal-rank conjugate residue test.
`realOrdinaryNormalizedGeneration` and `complexOrdinaryNormalizedGeneration`
give tests whose normalized values cover the spectral plane.
Covering lets the proof divide locally by a nonvanishing normalized value.
In unequal ranks the global test integrals are entire, and symmetry of the
pair factors handles either order of the ranks. In equal ranks the
split-centre condition confines the possible simple poles of the global
integral to \(0\) and \(1\). Its residues detect the invariant period.
A nonzero period forces contragredience, and the actual conjugate pair
supplies a test with positive period. Comparison of the Euler factors
transfers this pole criterion to the specified pair.
[Functional equation and local inputs](CuspidalPairPoleFactorizationReduction.md)
[Real normalized continuation](../RankinSelberg/RealOrdinaryNormalizedContinuationProof.md)
[Real normalized generation](../RankinSelberg/RealOrdinaryNormalizedGenerationProof.md)
[Pole reduction](CuspidalPairPoleReduction.md)

For the strip bound the proof combines the bound far to the right from the
Euler product and the bound far to the left from the completed functional
equation. The strip growth of a nonzero normalized test and the quotient
growth estimate allow Phragmén–Lindelöf to be applied after clearing the
possible poles. Real ordinary strip growth uses the inclusion in uniform
character-list models and their growth estimates in equal, adjacent, and
larger-gap ranks. Cogdell derives the strip bound from the global integrals
when the ranks are equal or adjacent and cites Gelbart–Shahidi for larger
rank gaps. The proof here uses instead the strip growth of the normalized
archimedean tests uniformly in all rank ranges.
[Real strip growth](CuspidalPairPoleGapGrowthReduction.md)
[Pole reduction](CuspidalPairPoleReduction.md)

## Provenance

- J. W. Cogdell, *Analytic theory of L-functions for GL_n* (2004),
  `cogdell-2004-analytic-theory-gln`, SHA-256
  `8117f145869274324b12344dc83fa3289e3bd27c515b8d0d4a0211cd64174944`.
  The factorization of the global integrals and the local-to-global
  functional-equation argument are in the proof of Theorem 4.1, printed
  pp. 219–220 (PDF pp. 222–223). The pole argument is in §4.2 and
  Theorem 4.2, printed pp. 221–222 (PDF pp. 224–225), with the
  equal-rank residue calculation in §2.3, printed pp. 208–211
  (PDF pp. 211–214). The strip bound
  is item 2 of Theorem 4.1. The discussion is on printed pp. 220–221
  (PDF pp. 223–224).
- J. Getz and H. Hahn, *An Introduction to Automorphic Representations*
  (2024), `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
  The Euler product is (11.23), printed p. 308 (PDF p. 319).
  The split-centre normalization is (2.20), printed p. 68
  (PDF p. 85), and the pole and strip conclusions under that normalization
  are in Theorem 11.7.1, printed p. 309 (PDF p. 320).
- H. Jacquet, *Archimedean Rankin–Selberg integrals* (2009),
  `jacquet-2009-archimedean-rankin-selberg`, SHA-256
  `7a11766eadf25fb7452ce7faa193469791796f572fc654c8fe90a8608bb46afe`.
  The local analytic properties and functional equations are in Theorem 2.1,
  and the local generation arguments are in Theorems 2.3, 2.6 and 2.7,
  author-posted pp. 6–10. The real character-list growth estimates use
  the equal and adjacent cases of §8, pp. 54–60, and the larger rank gaps
  in §§9–10, pp. 61–81.
