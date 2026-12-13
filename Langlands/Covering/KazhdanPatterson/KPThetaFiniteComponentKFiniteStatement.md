# Finite components of the exceptional residue on compact-finite sections

This variant of `KPThetaFiniteComponentStatement` uses the submodule
`kpArchimedeanFiniteEisensteinSections` of `KPCoverBorelAutomorphy` throughout.
Write \(F\) for this intersection of smooth finite-level Eisenstein sections with the vectors
whose right translates by the preimage of the standard archimedean compact subgroup span
a finite-dimensional complex space. The ambient function types are unchanged.

`KPThetaFiniteComponentKFiniteProperties` uses the supplied rational lift. It takes the same
exceptional character, real exponent, root Hecke characters and completed L-functions as
`KPThetaFiniteComponentProperties`. The dominant chamber identity for flat families,
meromorphy on the common set \(U\) and the normalized limit `IsKPExceptionalResidue` for
\(\theta\) are all required only for inputs in \(F\). The assertion is conditional on such
continuation and residue data. `KPThetaFiniteComponentKFiniteStatement` specializes this property
to the Hilbert-symbol cover with its rational lift under the inverse-symbol defect and
torus injectivity hypotheses, for every injective coefficient character.

For each finite place \(v\), let \(j_v\) be `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding`.
The local splitting data must make `kpFinitePlaceCoverEquiv` a homeomorphism. The inducing
character data \(P\) use `kpFinitePlaceCoefficientCharacter` and agree with \(\omega\)
on central elements whose image under \(j_v\) belongs to `kpPowerCenterPreimage`.
For each lift of the longest permutation, Haar measure and local intertwiner \(I\)
satisfying `HasKPIntertwiningIntegral`, put \(V_0=\operatorname{im} I\), with the
representation `kpPrincipalSeriesIntertwinerImage`.

The conclusion `IsRightTranslationIsotypic` says that the ranges of equivariant complex
linear maps from \(V_0\) into \(\operatorname{span}_{\mathbb C}\{\theta f:f\in F\}\)
span that space, and some such map is nonzero. The local group acts by right translation
through \(j_v\). This is a one-place version of the tensor product description in
Kazhdan and Patterson, *Metaplectic forms*, Theorem II.2.1, p. 118. It asserts neither a
restricted tensor product decomposition nor an action of the full archimedean group.
