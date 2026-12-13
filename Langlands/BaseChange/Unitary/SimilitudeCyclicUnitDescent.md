# Cyclic descent for units

For commutative groups $A,B$, a homomorphism $i:A\to B$ and an
endomorphism $s$ of $B$, `CyclicUnitDescent` records that $i$ identifies
$A$ with the fixed subgroup and that elements of cyclic product one are
of the form $z/s(z)$. Here the cyclic product is taken over $l$ successive
iterates, starting with the identity. Two elements with equal products
therefore differ by such a coboundary.

The proof transports these properties by compatible group isomorphisms
and combines them componentwise on products. For a cyclic scalar extension
$R\otimes_k L$ it rewrites the product using `cyclicTensor_norm_eq_prod`.
Injectivity of scalar extension reduces the remaining assertion to
`CyclicTensorHilbert90`. This formulation allows simultaneous descent of
the two factors of the ambient group of the similitude norm resolution.
