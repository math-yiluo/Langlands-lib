# Stable descent and middle-degree occurrence on the Harris CM tower

`RightFrame.clozelStableDescentOccurrenceSupercuspidal` proves
[`ClozelStableDescentOccurrenceSupercuspidalStatement`](HarrisClozelStableDescentSupercuspidalStatement.md)
at universes `wS` and `wR`. Given the matching, involution-stable summand `T`
of the division group and the other hypotheses of the statement, the theorem
produces a similitude transfer whose finite part occurs in degree `r` for
`n = r + 1`. Both conclusions use the same coefficient system and small level.

The proof applies the [stable descent reduction](HarrisClozelStableDescentSupercuspidalReduction.md)
`clozelStableDescentOccurrenceSupercuspidal_of_automorphicTransfer_of_matsushima`
to two theorems.

1. The reduction passes supercuspidality of `P.localComponent w` at the divided
   place to [the automorphic transfer](HarrisClozelAutomorphicTransferSupercuspidalProof.md)
   `clozelAutomorphicSimilitudeTransferSupercuspidal D C`. This yields a number
   field `K`, an embedding `j` into the complex numbers, a finite part `πf`,
   an algebraic coefficient system `ρ` and a level `U`. Together with the
   right-frame comparison `IsClozelSimilitudeTransfer D C S.isoClass j πf ρ U`,
   it gives a nonzero vector fixed by `(inverseOpposite U.obj).subgroup` and
   `D.IsCohomologicalAutomorphicFinitePart C j πf ρ r`.
2. The first conjunct of `IsClozelSimilitudeTransfer` gives admissibility of
   `πf`. The reduction supplies this, the fixed vector and the cohomological
   realization to [Matsushima occurrence](../HarrisCMMatsushimaOccurrenceProof.md)
   `cmHarrisMatsushimaOccurrence`, using the division and signature hypotheses
   of the statement. The result is `CMHarrisMiddleDegreeOccurs` for `ρ`, `πf`
   and `U`. For each finite place `ℓ` of `ℚ` and each `λ` of `K` above `ℓ`,
   with the stipulated derived categories and fixed-vector comparison, the
   degree-`r` Hecke multiplicity space over the completion at `λ` is nontrivial.

The reduction pairs this occurrence with the original transfer for the very
same witnesses. In particular the choice of `U` precedes the quantifiers over
`ℓ` and `λ`.
