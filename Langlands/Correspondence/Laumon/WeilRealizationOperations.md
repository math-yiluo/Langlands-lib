# Operations and Weil realization

The realization functor on bounded constructible complexes in
`FourierRealization` commutes with integer shifts, inverse image, compactly
supported direct image and extension by zero. These comparisons provide the
operations used in Laumon's Fourier transform and in its application to open
extensions (Laumon 1987, (1.2.1.1), (1.2.2.9) and (2.4.2)).

The proof works after postcomposition with the fully faithful inclusion and
derived coefficient equivalence of native Weil complexes. The comparison
`WeilComplex.finiteBaseNativeDescentComparison` identifies the resulting
realization with derived inverse image on the geometric fibre, carrying its
canonical Frobenius structure. This derives the shift comparison from the
derived functor and the inclusions. Inverse image uses the Frobenius-compatible
base-change isomorphism for pullback. Compactly supported direct image uses
`boundedConstructibleLowerShriekOfCompactificationGeometricFiberWeilIso` and
native independence of the compactification to use the same compactification
in both models. For open extension, the geometric-fibre comparison is the mate
of the pullback comparison. The native open extension is isomorphic to the
compactly supported direct image along the immersion.
