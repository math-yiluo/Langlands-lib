# Determinant shifts in ordered refinements

In normalized induction, a determinant character of a whole block restricts
to the product of the same determinant characters of its subblocks. This
accounts for the shifts of the centered embeddings in the
Mœglin–Waldspurger segment diagram in §I.8.

`rankCastAddShiftEquiv` transports the factors along the equality of ranks.
After transport, twisting by a second character adds the corresponding
complex exponent. `shiftedRefinementStageMaps` twists the block intertwiner,
distributes the determinant character using the normalized product twist
equivalence, and identifies the resulting smaller block actions with the
prescribed refined inducing data.

The determinant character is trivial at the identity, so each shifted
inner section has the same value there after transporting its coefficients.
The rank transports cancel when the tensor is returned to the fine block
order. `shiftedRefinementCoefficientMap_eq` proves the resulting equality
with the fixed coefficient map by checking it on pure tensors.
