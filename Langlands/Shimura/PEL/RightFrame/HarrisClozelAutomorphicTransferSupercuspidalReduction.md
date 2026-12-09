# Reduction of Clozel's automorphic similitude transfer at a supercuspidal place

The proposition `ClozelAutomorphicSimilitudeTransferSupercuspidalReductionStatement` in
`Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferSupercuspidalReduction`
is defined in the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`.
For the Harris division datum `D` and signature charts `C`, seven inputs imply
`ClozelAutomorphicSimilitudeTransferSupercuspidalStatement D C`.
The theorem `clozelAutomorphicSimilitudeTransferSupercuspidal_of_inputs` proves
this proposition.

| Input | Proposition |
| --- | --- |
| Unitary descent at the divided place | `ClozelUnitaryDescentSupercuspidalStatement D C` |
| Rational cohomological occurrence | `ClozelSimilitudeOccurrenceStatement D C` |
| Conjugation of cohomological finite parts | `D.CohomologicalFinitePartConjugationStatement C` |
| Restriction constituents | `D.SimilitudeRestrictionConstituentStatement` |
| Uniqueness of the finite constituent | `HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement ℚ D.rationalUnitaryGroupScheme` |
| Restricted spherical matching | `D.UnitaryRestrictedSphericalMatchingStatement` |
| Right-frame Kottwitz polynomial existence | `KottwitzLocal.FramePolynomialExistenceStatement D.toSecondKindInvolution (r + 1) hΦ` for the Harris CM section |

## Proof

The proof follows `clozelAutomorphicSimilitudeTransfer_of_inputs` from
`HarrisClozelAutomorphicTransferReduction`. The hypothesis
`(P.localComponent w).IsSupercuspidal` enters the unitary descent at `w`.
The Harris charts give connected reductivity of `D.rationalUnitaryGroupScheme`
via `D.rationalUnitaryGroupScheme_isConnectedReductive C`. Descent then gives an
irreducible summand `T₀` with the finite base-change comparison at compact open
levels and the required archimedean occurrence.

The regular highest weight of `S` and the archimedean occurrence in `T₀` give
the rational similitude occurrence. Its data include a common field `K`, an
embedding `j : K → ℂ`, a cohomological finite part `π_f`, a regular coefficient
system `ρ`, and the central algebraic Hecke character and local maps.
Irreducibility after complex scalar extension makes `π_f` nonzero, and smoothness
gives a nonzero vector fixed at a small level `U`.

The descent comparison at `inverseOpposite U.obj` supplies the unitary spectra
to `isClozelSimilitudeTransfer_of_occurrence`. The restriction, uniqueness,
matching, and polynomial existence inputs give the right-frame transfer for
`clozelFrameEmbedding j`. The conjugation input gives cohomological occurrence
for this same embedding, with the same `π_f` and `ρ`. The fixed vector remains at
the inverse-opposite level for `U`.

## Origin

The unitary descent input comes from Clozel's Proposition 4.11. The similitude
and right-frame steps use the Library reduction of the arguments in §5.2,
including Lemma 5.6 and (5.17)–(5.31), with the central normalization of §5.3.
[Clozel, Publ. Math. IHÉS 73 (1991)](https://www.numdam.org/item/PMIHES_1991__73__97_0/).
