# Extending a compact weight basis

`VoganLieResolution.minusSpace` is the negative eigenspace of the complex-linear Cartan involution $θ$. The formulas $(x+θx)/2$ and $(x-θx)/2$ split the complex Lie algebra into the compact algebra and this space. Compatibility of $θ$ with Lie brackets gives stability under the compact algebra and puts the bracket of any two vectors in the negative eigenspace in the compact algebra.

For a `CompactFlag`, the compact Cartan acts on the full complex Lie algebra. `CompactFlag.tracePairing` endows this action with the pairing $B(x,y)=\operatorname{Tr}(xy^\dagger)$ from the complex trace form. Its real part is positive on nonzero diagonal inputs. Cyclic invariance gives the adjoint of $\operatorname{ad}(t)$ as $\operatorname{ad}(t^\dagger)$, and $t^\dagger$ belongs to the same Cartan because there the adjoint is minus compact conjugation.

`CompactFlag.exists_symmetricWeightBasis` restricts this pairing to the negative eigenspace and obtains a weight basis by `AdjointPairing.exists_basis`. Transporting the product of the given compact weight basis and this new basis along the sum isomorphism gives a `SymmetricWeightBasis`. This realizes the abstract basis hypotheses of the grading argument for a real reductive group.
