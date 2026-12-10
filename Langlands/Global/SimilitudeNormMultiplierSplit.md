# Splitting the norm and multiplier torus

Let \(k \subset F \subset E\) be a tower of finite separable extensions
with \(E/F\) quadratic. For an exponent \(n\), the common target of the
reduced norm and multiplier maps consists of a center unit \(z\) and a ground
unit \(a\) satisfying \(z\bar z = a^n\) after scalar extension to the center.
This is the group scheme defined in `SimilitudeNormMultiplierScheme`.

Over an extension \(\Omega/k\) splitting the minimal polynomials of \(E/k\),
the separable tensor decomposition gives one coordinate of \(z\) per
\(k\)-embedding \(E \to \Omega\). Precomposition with the nontrivial
automorphism of \(E/F\) pairs these embeddings without fixed points.
`normMultiplierEmbeddingReps` chooses the earlier embedding in each pair
under a finite ordering. A target point gives the unit \(z_i\) for each
representative and the multiplier \(a\). The inverse fills in the partner
coordinate by \(a^n/z_i\).

`restrictedNormMultiplierSplitIso` realizes these coordinates as an
isomorphism with a split torus over \(\Omega\). In the proof, the nested
tensor product of the center with the test scheme's global sections first
reduces to a single tensor product over \(k\). The evaluation formula on
pure tensors identifies the conjugation and scalar maps in the coordinate
algebra. It also proves that the coordinates commute with restriction of
test schemes. The isomorphism follows from the natural point models.
`restrictedNormMultiplierGroupScheme_isTorus` takes \(\Omega\) to be a
separable closure of \(k\).
