# Connectedness of complex points of an integral affine scheme

`connectedSpace_of_complexDomain` proves that the complex points of a
finitely generated complex algebra which is a domain are connected, in
the evaluation topology of `AlgPoint`.

Noether normalization (`exists_finite_inj_algHom_of_fg`) makes the
algebra \(B\) a finite faithful algebra over a complex polynomial ring
\(\mathbb A\). By `exists_generator_and_multiplier` choose \(b \in B\) and a
nonzero \(d \in \mathbb A\) with \(dB\) contained in \(\mathbb A[b]\). Let \(p\)
be the minimal polynomial of \(b\), monic and irreducible, and \(g\) the
polynomial from `exists_separable_specialization_open`, so that the
specializations of \(p\) are separable where \(g \ne 0\). Put \(D = dg\).

Over the locus \(D \ne 0\), the map `toMinpolyRootLocus b` to the root
locus of \(p\) is injective: the parameter coordinates and the value at
\(b\) determine the value at every \(x \in B\), because \(d\,x\) is a
polynomial in \(b\) and \(d\) does not vanish. This restricted map is
continuous, closed and surjective (`toMinpolyRootLocus_closed_surjective`),
hence a homeomorphism onto the part of the root locus over \(D \ne 0\),
which is connected by `connectedSpace_complexRootLocus`. Its inverse
image is dense in the complex points of \(B\), because the projection
to the parameters is open (`isOpenMap_finiteAffineProjection`) and the
locus \(D \ne 0\) is dense. The closure of a dense connected subset is
the whole space.
