# Exterior generators for the compact relative complex

Write \(B=K\cap L\) and let \(T=\mathfrak k_{\mathbb C}/\mathfrak b_{\mathbb C}\) for the compact tangent quotient. `compactGenerators` gives the compact Levi pair module
\[
  \bigwedge^n T \otimes \tau|_B .
\]
These are the generators suggested by the alternating maps in `compactCochains`, with the compact type moved to the source of the maps.

`compactTangentLie` descends the adjoint Lie action along the quotient. To prove continuity of its group counterpart in matrix coefficients, lift the vector to the compact Lie algebra and extend the pulled back functional to the ambient Lie algebra. Differentiation follows from compatibility of the compact intermediate pair. For the exterior power, apply the coefficient continuity result for an exterior power tensored with a line and remove the trivial line by the tensor unit isomorphism. The exterior power derivative formula supplies the Lie action, whose covariance follows from the compact type differential property. Finite dimensionality gives local finiteness.

`restrictedType` uses the compact Levi inclusions on the group and Lie algebra. The tangent map and compatibility with conjugation give the module identities. The finite tensor product construction then combines this module with `compactWedge`.
