# Reduction of Clozel's automorphic similitude transfer

Module `Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferReduction`, namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`.

## Statement

`clozelAutomorphicSimilitudeTransfer_of_inputs`: for the division datum `D` of rank `r + 1`
over the CM field `F` and the Harris signature charts `C`,
`ClozelAutomorphicSimilitudeTransferStatement D C`
(`Langlands.Shimura.PEL.RightFrame.HarrisClozelAutomorphicTransferStatement`) follows from
seven statements:

| Hypothesis | Statement | Module |
| --- | --- | --- |
| `hDesc` | `ClozelUnitaryDescentStatement D C` | `…PEL.RightFrame.HarrisClozelUnitaryDescentStatement` |
| `hOcc` | `ClozelSimilitudeOccurrenceStatement D C` | `…PEL.RightFrame.HarrisClozelSimilitudeOccurrenceStatement` |
| `hConj` | `D.CohomologicalFinitePartConjugationStatement C` | `…Unitary.CohomologicalFinitePartConjugationStatement` |
| `hRes` | `D.SimilitudeRestrictionConstituentStatement` | `…Unitary.SimilitudeRestrictionConstituentStatement` |
| `hUniq` | `HarrisClozel.ClosedIrreducibleFiniteConstituentUniquenessStatement ℚ D.rationalUnitaryGroupScheme` | `…Unitary.ClosedIrreducibleFiniteConstituentStatement` |
| `hMatch` | `D.UnitaryRestrictedSphericalMatchingStatement` | `…Unitary.UnitaryRestrictedSphericalMatchingStatement` |
| `hFrame` | `KottwitzLocal.FramePolynomialExistenceStatement D.toSecondKindInvolution (r + 1) hΦ` | `…Unitary.KottwitzSphericalExistenceStatements` |

(`…` abbreviates `Langlands.Shimura`.) The conclusion is the full target proposition.

## Proof

Assume the hypotheses of the target statement: `D` is a division algebra, the rank condition,
the place `v₀` and the local conditions, the cuspidal realization `S` with presentation `P`,
the place `w`, the regular highest weight and conjugate self-duality, the unitary central
character with its unitary form `b`, and the summand `T` of the `L²` of the division group with
its local, archimedean and involution conditions.

1. `G₀ = D.rationalUnitaryGroupScheme` is connected reductive
   (`D.rationalUnitaryGroupScheme_isConnectedReductive C`). The unitary descent gives a closed
   irreducible summand `T₀` of `L²(G₀(ℚ)\G₀(𝔸))` with two properties. (i) At every compact
   open level, outside a finite set of primes, for each prime `p` unramified in `F` and
   each chart with the prescribed local level, `T₀` contains an irreducible admissible
   unitary constituent whose unramified base-change spectra equal those of the local
   components of `P` above `p`. (ii) For a regular weight, `T₀` has the cohomological
   archimedean occurrence for Clozel's coefficients.
2. The regular highest weight of `S` gives a strictly decreasing weight `wt` together with the
   infinitesimal character of `S`
   (`CuspidalOperatorRealization.isoClass_hasRegularHighestWeight_iff`). Property (ii) at `wt`
   is the hypothesis of the occurrence statement, which provides the following data:
   * a number field `K` with `j : K → ℂ`;
   * a finite part `π_f` over `K`, admissible and irreducible over `ℂ`;
   * a coefficient system `ρ`, irreducible over `K̄` and of regular highest weight;
   * the cohomological property `D.IsCohomologicalAutomorphicFinitePart C j π_f ρ r`;
   * an algebraic Hecke character `ω` of `L` giving the action of the imaginary quadratic
     scalars;
   * the local maps from the factors of `π_f` to `T₀`.
3. `π_f` is nonzero, since its scalar extension to `ℂ` is irreducible, hence a simple module.
   `A` is nontrivial, since `dim_F A = (r + 1)² > 0`. `π_f` is smooth, so some small level `U`
   of `D` fixes a nonzero vector of `π_f`
   (`AlgebraInvolution.exists_smallLevel_fixedVector`,
   `Langlands.Shimura.PEL.RightFrame.HarrisSmallLevelFixedVector`).
4. The output is `K`, the embedding `clozelFrameEmbedding j` (the complex conjugate of `j`),
   `π_f`, `ρ` and `U`:
   * `IsClozelSimilitudeTransfer D C S.isoClass (clozelFrameEmbedding j) π_f ρ U` is
     `isClozelSimilitudeTransfer_of_occurrence`
     (`Langlands.Shimura.PEL.RightFrame.HarrisClozelOccurrenceTransfer`), applied to the data
     of step 2, the fixed vector of step 3, and property (i) at the level
     `inverseOpposite U.obj`;
   * the fixed vector is the one of step 3;
   * since `clozelFrameEmbedding j = conj ∘ j`, the conjugation statement turns
     `IsCohomologicalAutomorphicFinitePart C j π_f ρ r` into the same property for
     `clozelFrameEmbedding j`.

## Origin

Clozel's Proposition 4.11 gives the unitary descent. Lemma 5.6 and (5.17)–(5.18) in §5.2,
pp. 137–139, give the passage to the similitude group. The `GL_n` components of the unitary
base change appear in (5.21)–(5.22), p. 140. The subsequent local calculation is
(5.24)–(5.31), pp. 140–141, with the CM modification in §5.3, pp. 142–144.
[Clozel, Publ. Math. IHÉS 73 (1991)](https://www.numdam.org/item/PMIHES_1991__73__97_0/).

The reduction expresses these steps using the seven statements above. The conjugation premise
transports the cohomological realization for `j` to the conjugated embedding used in
`RightFrame.IsClozelSimilitudeTransfer`.
