# Holomorphy of the normalized Eisenstein series on compact-finite sections

`kpEisensteinHolomorphyKFiniteStatement_holds` proves the last assertion of
Kazhdan and Patterson, *Metaplectic forms*, §II.1, Theorem II.1.3 (pp. 111–113),
in the form `KPEisensteinHolomorphyKFiniteStatement`. The sections in both
continuation hypotheses and in the conclusion are finite under the archimedean
compact subgroup.

The proof applies `kpEisensteinHolomorphyKFiniteFromInputs`. The reduction
supplies the root Hecke characters by `kpWeil_exists_isKPRootPowerHeckeCharacter`.
For every permitted choice of these characters and completed L-functions,
`kpNormalizedConstantTermHolomorphyKFinite` gives a holomorphic extension of
the normalized Borel constant term near each point of the closed positive
chamber outside the exceptional hyperplanes.

The reduction writes the normalizing product locally as a quotient of analytic
functions. Applying `kpEisensteinConstantTermPrincipleKFinite` with the coefficient
group in the universe of the number field transfers holomorphy to the series.
On the continuation domain the extension agrees with the series multiplied by
`∏_{i<j} Λᵢⱼ(1 + n(νᵢ − νⱼ))` wherever all the factors are analytic at their
arguments, as explained in `KPEisensteinHolomorphyKFiniteReduction`.
