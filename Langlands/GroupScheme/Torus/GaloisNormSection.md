# A section of the norm over the splitting field

Let $L/k$ be finite Galois, and let $T$ be an affine commutative group
as in `GaloisNorm`. The point formula in `GaloisNorm.norm_affinePoints`
and the tensor decomposition used in `GaloisNormSmoothnessProof` give a
section of the base-changed norm on underlying schemes. This version of
the calculation needs only a lift at a universal point.

For any $L$-algebra $A$, the algebra $L\otimes_k A$ is a product of copies
of $A$ indexed by embeddings $L\to L$ over $k$. To lift $x\in T(A)$,
`tensor_norm_surjective` puts $x$ at the identity embedding and the unit
elsewhere. The product of the coordinate maps on the affine coordinate
ring defines the point over the product algebra. After the inverse tensor
decomposition, evaluation of a conjugate at the identity gives the original
coordinate indexed by that automorphism. Evaluating
`TensorGaloisPoint.extend_norm` at the identity therefore gives $x$.

`exists_section` applies this to the coordinate algebra of $T_L$ and
the universal point. The affine base change and Weil restriction
comparisons turn its lift into a section over $L$.

For a homomorphism $q:G\to H$ over a field with a scheme section $s$ and
connected source, `geometry_of_section` maps $G$ to the kernel by
$g\mapsto g s(q(g))^{-1}$. It is surjective since $a\mapsto a s(1)$
is a right inverse on the kernel. Thus the kernel is connected. Its unit
makes it geometrically connected. The section makes $q$ surjective, so
`geometricallyConnected_of_geometricallyConnected_kernel` applies.

When $T_L$ is a split torus, `baseChange_geometry` applies this argument
to the section above. The source is connected since Weil restriction along
a finite separable field extension preserves tori, as does base change.
