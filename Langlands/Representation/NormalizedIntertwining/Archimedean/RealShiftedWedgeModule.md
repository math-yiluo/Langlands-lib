# A finite pair module for shifted exterior translation

For the real general linear group of rank $n$, `HighestStep.shiftedWedgePair n r c` has underlying space $(\bigwedge^r \mathbb C^n)^*$. The compact group acts by the contragredient of its exterior action. The Lie action in ordinary matrix coordinates is
$$
X\cdot f=-f\circ D_r(X)+c\,\mathrm{tr}(X)f,
$$
where $D_r$ sums the actions on the $r$ entries of an exterior product. The theorem `realShiftedWedgeModule` proves `RealShiftedWedgeModule` for all $n,r$ and complex $c$. This supplies finite dimensionality and the `IsShiftedWedge` hypothesis of `realSegmentQuotientWedge`. No relation between $n$ and $r$ is required for this construction.

## Derivation

The construction follows the pair axioms in `HarishChandraPair.IsGKModule`. Scalar extension and matrix multiplication give the standard compact group representation. In ordinary coordinates the adjoint action is matrix conjugation, as one sees on simple tensors. This gives covariance, and composing the ambient derivative with the real linear map $A\mapsto \ell(Ax)$ gives the standard tangent formula.

`exteriorPair` uses `exteriorPowerLieHom` for the Lie action. Compact finiteness follows from finite dimensionality. For continuity, expand an exterior monomial in coordinates inside the multilinear form defined by a functional. Its coefficients are finite sums of products of continuous entries. Extend by the spanning property of monomials. The lemmas `hasDerivAt_exteriorPower_map` and `exteriorPower_map_comp_derivation` transfer the derivative and covariance identities.

Take `ModuleRep.finiteDual`, then add the Lie character $c\,\mathrm{tr}$ using `translationScalarTwist`. The trace vanishes on commutators and is invariant under conjugation. Every compact tangent vector comes from a real skew-symmetric matrix, hence has trace zero. The compact action therefore still has the required derivative. Finally `standardLie_unit` and `traceCharacter_unit` evaluate the two terms on matrix units. The identity linear equivalence realizes `IsShiftedWedge`.
