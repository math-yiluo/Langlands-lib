# Uniqueness from right jets on the compact subgroup

`eq_of_unitary_rightJets` identifies two smooth real analytic functions on
`GLₙ(F)` from equality of their iterated right derivatives at unitary
matrices.

Multiplication by the inverse of an invertible matrix expresses the
coordinate derivative through derivatives along the fields `g ↦ g X`.
Induction on derivative order, using the product estimate for iterated
Fréchet derivatives, turns a zero right jet into a zero coordinate jet. A
real analytic function with a zero coordinate jet vanishes near the base
point, and the analytic identity principle extends this vanishing on its
connected component. The component coverage theorem
`Langlands.Global.ArchimedeanGL.exists_unitary_mem_connectedComponent`
supplies a unitary base point for every invertible matrix.

`eq_of_unitaryEval_of_blockLaplacian` applies this uniqueness to two smooth
linear realizations that commute with the same right derivative action.
Monic block Laplacian relations give analyticity in both realizations.
Equality on the compact subgroup for every vector then gives equality of
right jets there by applying the evaluations to the differentiated vectors.
