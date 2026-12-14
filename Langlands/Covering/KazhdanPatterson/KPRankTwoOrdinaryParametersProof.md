# Recovering the ordinary principal series from the Euler polynomial

`kpRankTwoOrdinaryParameters` proves
[`KPRankTwoOrdinaryParametersStatement`](KPRankTwoOrdinaryParameters.md).
For the ordinary cuspidal realization of $\mathrm{GL}_2$, the proof works at
**every** finite place outside the exceptional set of the given spectral
system. Either ordering of the two parameters gives the full local component.

## Obtaining the generic spherical representation

By `CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff`, choose a
presentation $P$ of the given realization which produces exactly the given
system. Fix a place in its domain. In `kpRankTwoOrdinaryParametersAt`, the
unramified data of $P$ give irreducibility and admissibility of its local
component $L$ through the nonzero finite slice. `P.hasSpectrum` supplies its
spherical spectrum. Injectivity of `Eigenvalues.eulerPolynomial` identifies
that spectrum with the unordered tuple associated to the prescribed $z$.

The component $L$ is a nonzero cuspidal subspace. Apply
`CuspidalWhittaker.exists_localWhittakerFunctional` to it. The local additive
character is nontrivial and trivial on the integers, so
`isGeneric_of_integerTrivial_character` gives genericity of the corresponding
$p$-adic representation for a nontrivial unitary additive character.

## Identifying the full induction

Write $F$ for the $p$-adic field, $q$ for its residue cardinality and
$\mu_i(a)=z_i^{\operatorname{ord}_F(a)}$. At a uniformizer, the normalized
absolute value is $q^{-1}$. Thus either exceptional ratio for $\mu_0/\mu_1$
would imply $z_1=qz_0$ or $z_0=qz_1$. Both contradict
[`kpRankTwoGenericSpectrum`](KPRankTwoOrdinaryGeneric.md).
The kernels of the $\mu_i$ are open, so
[`rankTwoLinearPrincipal_irreducible`](KPRankTwoLinearIrreducibility.md)
proves irreducibility of their normalized principal series.

`ordinary_identification` uses the Iwasawa decomposition to extend the
spherical tensor to a fixed smooth function. Its value at the identity
ensures it is nonzero. On the fixed space the standard Hecke operators are
sums over labelled representatives. `principalSeries_sum_labelledRep` gives
the scalars for $z$ on this entire space. The principal series is admissible,
so `sphericalHeckeSpectrumDetermination` identifies it with the generic
spherical representation obtained from $L$.

## Passing between completion models

`kpNormalizedProductInducedFieldEquiv` adapts the argument of
[block field transport](../../Representation/Induction/BlockFieldTransport.md)
to a bicontinuous ring isomorphism $e:F\to E$. Entrywise transport preserves
parabolics and commutes with Levi projections. Invariance of normalized
absolute values gives equality of the determinant norms and hence the
parabolic half-moduli. Checking on pure tensors now verifies the covariance
needed to precompose smooth induced functions with the group isomorphism.

The integer valuations agree under $e$, so $\chi_i(e(a))=\mu_i(a)$ for the
prescribed unramified pair on $E$. In `KPHasUnramifiedPair.transport` this
identity identifies the one-dimensional inducing factors. Preservation of
the absolute value also pulls any exceptional ratio back to one over $F$.
`kpRankTwoOrdinaryLocal` combines these facts with the spherical identification.
Only bicontinuity of the ring isomorphism is needed. The equality of the
completion topology with the canonical $p$-adic topology supplies this in
the local application.

Finally $L$ includes injectively into the local realization, giving a nonzero
intertwiner, and its isotypic part is the whole realization by the presentation.
`componentWitness_of_surjection` transfers these properties along the
principal series equivalence. The pointwise conclusion immediately gives
the cofinite assertion.
