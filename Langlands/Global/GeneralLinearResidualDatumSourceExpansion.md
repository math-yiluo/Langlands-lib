# The source expansion in the normalized block-swap formula

For ranks \(r+1,t+1\), fix spectral presentations \(D,D_d\) of the two
inducing realizations \(T,\operatorname{dualRealization}(T')\). The following
data allow a comparison of the two sides of the block swap using the same
finite sum of tensors.

* `IsSwapCharacterFactor D t v c` says that the first local factor at \(v\),
  with the canonical topology, has a scalar character \(\omega\) such that
  \(c=(\omega(-1)^{t+1})^{-1}\). This is the change of representative in
  `exists_localFactor_blockSwap_normalized`. Since \((-1)^2=1\), the lemma
  `IsSwapCharacterFactor.sq` gives \(c^2=1\).
* `IsSwapSourceExpansion` records the value of the section \(\varphi\) on
  every product of a semilocal point at \(S\), an infinite point and
  `blockSwapFiniteBase r t S g`. The base agrees with the Weyl translate
  of \(g\) outside these places and is the identity there at the places
  being varied. Each summand applies a linear map to the tensor of finite
  source evaluations and uses `jointTransport` with the tensor of infinite
  vectors at the given infinite point. The formula retains the flat shifts
  from parameter zero to zero, matching `blockSwapFlatNormalizedSum`.

## Simultaneous factorization

`exists_swapSourceExpansion` uses a finite pair factor choice, irreducible
admissible components of \(D_d\) on \(S\), a section spherical outside
\(S\), the specified product measures from the finite self-dual measures,
infinite additive Haar measures, the joint flat factorization and standard
archimedean normalized presentations. It produces normalized presentations
regular simultaneously in a right half-plane, finite character factors
as above and positive infinite measure ratios. For each \(g\) integral
outside \(S\), it supplies a source expansion whose **same** linear maps
and local vectors give
\[
  \texttt{blockSwapArchimedeanIntegral}(s,g)
   =\texttt{blockSwapOmittedScalar}(s)\,
     \texttt{blockSwapGlobalNormalizedValue}(s,g)
\]
in that half-plane whenever the twisted kernel is integrable. The omitted
scalar uses the pair denominator and completed epsilon product formed with
the indicated parameters and the dual of the second archimedean parameter.
This identity concerns the integral after separating the places outside
\(S\) and infinity. It makes no assertion about the value of either side
at zero.

The proof refines the argument of
`blockSwapArchimedeanIntegral_eq_omittedScalar_mul`. It takes rational
presentations regular far to the right from
`exists_localFactor_blockSwap_normalizedValue` and applies the local
comparison again with scalar characters supplied by
`exists_hasScalarCharacter_canonRep`. This specifies the finite multipliers.
The cleared archimedean formula and `blockSwapArchimedeanIntegral_flat_cleared`
then give the flat section identity and the integral identity together.
At parameter zero the twists and the height in the section identity are
one. In the right half-plane the proof uses the intertwining integrals and
`blockSwapNormalizingRatios_eq_omittedScalar`, dividing by the nonvanishing
products of denominators via `BlockSwapGlobal.eq_mul_div`.
