# Multiplicity of roots of a θ-stable Cartan subalgebra

`finrank_cartanRootSpace_eq_one` proves that the space of each root of a
θ-stable Cartan subalgebra has complex dimension one, as in Wallach,
*Real Reductive Groups I*, 0.2.1 (2).

`complexLieAlgebraCoefficient` applies a real linear functional to the
scalar factor of the complexification. The real and imaginary functionals
extract the two real vectors in `X = 1 ⊗ U + i ⊗ V`. Applying them to
the equations for the zero root space shows that both vectors centralize
the real Cartan subalgebra. Self-normalization then puts both in it,
as recorded in `exists_cartan_parts_of_mem_zeroRootSpace`.

`complexTraceForm_lie_cyclic` gives the invariant trace form identity
\(B([X,Y],Z)=B(X,[Y,Z])\) on the complexified Lie algebra.
`lie_mem_cartanRootSpace_add` uses the Jacobi identity to show that
the bracket of two Cartan root vectors lies in the space of the sum
of their weights.

The proof uses the complex trace form and the conjugate-linear involution
from `CartanRootCharacterDuality`. Given a nonzero root vector `X`, its
image `Z` under that involution lies in the opposite root space, and the
trace pairing of `X` and `Z` is nonzero. Their bracket `H` belongs to the
complexified Cartan. It is fixed by the involution. Hence its trace pairing
with itself is nonzero, which shows that the root evaluated on `H` is
nonzero. Scaling `H` and `Z` gives an `sl₂` triple.

A vector in the root space that pairs to zero with `Z` has bracket zero
with `Z`. With the opposite `sl₂` triple it would be a primitive vector
of weight `−2` if nonzero. The primitive-weight theorem rules this out.
Subtracting a suitable multiple of `X` then shows that every vector in
the root space is a multiple of `X`.
