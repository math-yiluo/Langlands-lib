# Local triviality on the complex points of an elementary fibration

`elementaryFibrationLocalTriviality` proves
`ElementaryFibrationLocalTrivialityStatement` from
[`ElementaryFibrationTopology`](ElementaryFibrationTopology.md). For a
morphism \(f:X\to S\) as in that statement, the proof gives, at each
complex point of \(S\), an open neighbourhood \(V\) and a homeomorphism
\(f(\mathbb C)^{-1}(V)\simeq V\times F\) whose first component is \(f(\mathbb C)\).
This is the local triviality assertion in SGA 4, tome 3, Exposé XI,
Variante 4.6 (printed p. 77, scan p. 80).

## Proof

On an affine base of fixed smooth dimension, write the relative curve
compactification as \(X\hookrightarrow P\leftarrow D\) over \(S\), with
\(p:P\to S\) proper and smooth of relative dimension one. On complex points,
the open immersion identifies \(X(\mathbb C)\) with the complement of the
image of \(D(\mathbb C)\). The proof uses the field-valued point
stratification for a closed immersion and the lifting property of the
complementary open immersion. The image of \(D(\mathbb C)\) is therefore
closed.

Choose a smooth affine point chart of \(S(\mathbb C)\) around the base point.
The [étale boundary charts](../../AlgebraicGeometry/PointManifold/Analytic/BoundaryCharts.md)
give a fibred atlas for \(P(\mathbb C)\) over the source of this chart,
adapted to \(D(\mathbb C)\). Take a closed coordinate ball contained in the
chart target. Its image under the inverse chart is compact. Properness on
complex points makes its inverse image under \(p(\mathbb C)\) compact as
well. The real \(C^2\) form of
[`IsFibredAtlas.exists_trivialization_compl`](../../Geometry/Ehresmann/Trivialization.md)
now trivializes the complement over a smaller open ball. The model fibre is
the part of the central fibre in the complement, with its subspace
topology. Transport the homeomorphism from coordinates to the base
neighbourhood and from the complement to \(X(\mathbb C)\).

For a general base, take a smooth affine open neighbourhood of the scheme
point underlying the given complex point and pull back the compactification.
The two open immersions on the base and total space induce open embeddings
on complex points. The pullback lifting property identifies the image of
the restricted total space with the inverse image of the embedded
neighbourhood. Transporting the affine trivialization gives the stated
homeomorphism, with the same projection identity. The comparison
`rationalSchemePointHomeomorph` identifies the topologies used by the
chart construction and by `schemePointTopCatFunctor`.
