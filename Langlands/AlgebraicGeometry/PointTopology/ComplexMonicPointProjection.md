# Monic root models of finite affine complex point maps

Write \(\mathbb A\) for the complex polynomial ring in \(n\) variables.
For a polynomial \(P\) in one variable over \(\mathbb A\),
`adjoinRootPointHomeomorph` identifies the complex points of
\(\mathbb A[T]/(P)\), with the affine evaluation topology, with the root
locus \(\{(x,t) \mid P_x(t) = 0\}\) in \(\mathbf C^n \times \mathbf C\) with the
subspace topology. In one direction a point is sent to its values on the
coordinates and on the adjoined root. In the other, evaluating a
polynomial representative gives a continuous function of those
coordinates.

Now let \(B\) be a domain and a complex algebra which is a finite faithful
\(\mathbb A\)-algebra, compatibly with the complex structure. The ring
\(\mathbb A\) is a unique factorization domain, hence integrally closed, so
the minimal polynomial of an element \(b\) of \(B\) is monic and generates
the kernel of evaluation at \(b\). `adjoinMinpolyToAlgebra b` is the
resulting injective map from \(\mathbb A[T]/(\operatorname{minpoly} b)\) to
\(B\), and `toMinpolyRootLocus b` is the induced map from the complex
points of \(B\) to the root locus of the minimal polynomial. Its first
coordinates are the values on the variables of \(\mathbb A\)
(`toMinpolyRootLocus_fst`) and its last coordinate is the value at \(b\)
(`toMinpolyRootLocus_snd`).

`toMinpolyRootLocus_closed_surjective` proves that this map is closed and
surjective. Surjectivity is `surjective_precomp_of_injective_integral`
for the finite injective map of algebras. Closedness comes from
properness of the point map of a module-finite algebra map,
`AlgPoint.isProperMap_precomp_of_moduleFinite`.

`isOpenMap_finiteAffineProjection` proves that the map from the complex
points of \(B\) to \(\mathbf C^n\), given by the values on the variables, is
open. Thus a finite dominant map from an integral affine complex scheme to
complex affine space is open on complex points. The integral source is
needed: for the injective module-finite map
\(\mathbb A \to \mathbb A \times \mathbf C\), \(f \mapsto (f, f(0))\), with
\(n = 1\), the point of the second factor is open, and its image \(\{0\}\)
is not. Fix a point \(y\) in an open set \(U\) and choose an element \(b\)
separating \(y\) in its fiber (`exists_separating_element_in_fiber`). Only
\(y\) maps to the image of \(y\) in the minimal polynomial model of \(b\).
Since this map is closed, the complement of the image of the complement
of \(U\) is an open neighborhood of that image point. The projection of a
monic root locus is open (`isOpenMap_monicPolynomialRootProjection`), so
the image of \(U\) contains a neighborhood of the image of \(y\) in
\(\mathbf C^n\).

These constructions are derived. They are the affine openness step in the
proof, by Noether normalization, that a connected smooth complex scheme has
connected complex points. Milne uses that connectedness for the degree-zero
case of the comparison theorem: J. S. Milne, *Étale Cohomology* (1980),
III §3, discussion of the case \(i = 0\) of Theorem 3.12 before Lemma 3.14,
printed p. 118 (PDF p. 132).
