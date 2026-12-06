# A rational model of the cohomological similitude tensor factor

`ClozelRationalTensorModel` records a number field and its complex
embedding, a model of the finite factor of the selected norm-twisted
similitude summand, its equivariant complex comparison, and an
absolutely irreducible regular coefficient system with nonzero
middle-degree cohomology.

`exists_clozelRationalTensorModel` assumes the rational coefficient,
archimedean constituent uniqueness, and cohomological rationality
propositions. It takes a selected similitude tensor realization for
a closed irreducible unitary summand of a division datum. Its
signature hypothesis requires either `3 ≤ r + 1` or a real place
other than the distinguished one. At the given regular weight,
every qualifying Clozel coefficient system must give nonzero
cohomology in some degree with an irreducible archimedean constituent
embedded in the same unitary summand. Constituent uniqueness
transports this class to the selected restricted factor.
`ClozelNormalizedCoefficientCohomology` normalizes the scalar weight
and carries the class to the similitude pair. This normalization
preserves absolute irreducibility and regularity. The unitarity of
the original archimedean factor gives essential unitarizability
after the norm twist, so `cmHarrisActualDegreeConcentration` puts the
nonzero class in degree `r`.

Rationality applied over the initial coefficient field gives the
finite model over an extension field with a compatible complex
embedding. The rational coefficient proposition supplies a
coefficient over that extension field. The same normalization and
degree argument gives nonzero cohomology with that coefficient
and the selected twisted archimedean factor.
