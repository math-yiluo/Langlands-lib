# Assembly of Clozel's automorphic similitude transfer at a supercuspidal place

`RightFrame.clozelAutomorphicSimilitudeTransferSupercuspidal D C` proves
[`ClozelAutomorphicSimilitudeTransferSupercuspidalStatement D C`](HarrisClozelAutomorphicTransferSupercuspidalStatement.md).
The hypothesis at the divided place `w` is supercuspidality of `P.localComponent w`.
The conclusion uses a single field, embedding, finite part, algebraic coefficient
system and small level for the right-frame transfer, the nonzero fixed vector
and cohomological occurrence in degree `r`.

The proof supplies all seven arguments of the
[transfer reduction](HarrisClozelAutomorphicTransferSupercuspidalReduction.md)
`clozelAutomorphicSimilitudeTransferSupercuspidal_of_inputs`.

1. `clozelUnitaryDescentSupercuspidal D C` uses the hypothesis at `w` to
   descend to `D.rationalUnitaryGroupScheme`. The reduction obtains connected
   reductivity from `D.rationalUnitaryGroupScheme_isConnectedReductive C`.
2. `clozelSimilitudeOccurrence D C` uses the archimedean conclusion of descent
   and the regular weight to obtain the models `π_f` and `ρ` over `K` with
   embedding `j`. Irreducibility over `ℂ` implies that `π_f` is nonzero.
   Smoothness then gives a small level `U` with a nonzero vector fixed by
   `(inverseOpposite U.obj).subgroup`.
3. `D.cohomologicalFinitePartConjugation C` transports cohomological
   occurrence to `clozelFrameEmbedding j`, the complex conjugate of `j`.
   This keeps `K`, `π_f` and `ρ` unchanged.
4. `D.similitudeRestrictionConstituent`,
   `HarrisClozel.closedIrreducibleFiniteConstituentUniqueness` over `ℚ` for
   the same unitary group, and `D.unitaryRestrictedSphericalMatching`
   relate the restricted local representation to the finite comparison from
   descent at the inverse-opposite level. `KottwitzLocal.framePolynomialExistence`
   specializes to the Harris CM section via `isCMSection_harrisCMSection`.

The reduction uses these last four results in
`isClozelSimilitudeTransfer_of_occurrence`. Outside the union of the exceptional
primes from descent and the central character, the right-frame comparison uses
the same conjugated embedding as in the cohomology calculation. For the
central character `ω` supplied by the occurrence theorem, the twisting character
is `clozelTransferHeckeCharacter`, the conjugate of the pullback of `ω` along
the norm from `F` to `L`.
