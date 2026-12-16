# Dual coordinates for the smooth affine Lie scheme

Let $G$ be smooth and affine over $\operatorname{Spec}R$ and put
$L=\operatorname{Lie}(G)(R)$, the additive dual-number kernel over $R$.
`dualLieEquiv G` identifies the cotangent module at the identity with
$L^\vee$ by double dual evaluation and the dual of `kernelFunctional G R`.
`dualGenerator G` inserts linear forms into `functionAlgebra G` by the
inverse of this identification.

`VectorBundleStatement` states that $L$ is finite projective and its
localization is free on a principal neighborhood of each prime. This
permits different ranks on different components. It asserts the symmetric
algebra property `IsSymmetricAlgebra (dualGenerator G)` for the coordinate
ring, specifying the map from $L^\vee$. For an $R$-algebra $A$, the
function associated to $\varphi\in L^\vee$ evaluates on the vector
corresponding to $a\otimes x$ under `smoothKernelScalarExtension` as
$a\cdot\varphi(x)_A$. This module states these conclusions without proving
them.

## Mathematical origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §1.1, pp. 8–9, uses the affine Lie space, its algebra of
regular functions and scalar dilations for a split reductive group over a
field. See also §1.3.3, p. 11, for the Lie scheme of a twisted group, and
§2.1, p. 29, for the adjoint stabilizers. The source is
`ngo-2010-fundamental-lemma-published`, `Published - IHES 111 (2010).pdf`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

This vector bundle formulation is an internal derivation using
`Lie.SmoothScalarExtension`, finite projective duality and the universal
property of the symmetric algebra. The explicit evaluation condition
fixes the identification after arbitrary extension of scalars.
