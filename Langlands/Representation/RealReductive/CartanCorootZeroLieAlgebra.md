# Cartan coroots in the Lie algebra of the zero group

The trace form restricted to a Cartan subalgebra is nondegenerate. It
identifies each real linear functional with a unique vector and therefore
gives the unique vector specified by `IsCorootVector`.

A root vanishes on the Lie algebra centre because its nonzero root vector
brackets to zero with every central vector. The trace pairing of the
coroot with the split centre consequently vanishes. The ambient regular
trace is invariant under the positive involution, since left multiplication
by the involution of an element is adjoint to left multiplication by the
element. The split centre is fixed by the involution, so the coroot is also
orthogonal to it for the positive trace form. That orthogonal complement
lies in the Lie algebra of the zero group.

`corootVectorInCartanZeroLieAlgebra` represents the coroot in `𝔥 ∩ ⁰𝔤`.
Each parameter pairing evaluates the parameter on such a coroot and
takes its imaginary part. Thus the restriction to `𝔥 ∩ ⁰𝔤` determines
regularity.
