# Recovering the pinned character action

For the computation of the Lie factor in Waldspurger §5.4, `LiePinnedSplitting.pin_weights` obtains agreement of the pinned character action with ordinary Galois transport from the splitting. The geometric coefficient field has characteristic zero.

`DiagramPinned.includePoint` maps a geometric point of the split torus to the ambient group in the coordinates over the ground field. The maximal torus inclusion is a monomorphism, so this map is injective. Naturality of base change identifies its value on the inverse transport by $\tau^{-1}$ with the Galois conjugate by $\tau$.

The Springer identity gives equivariance of the splitting's pinned points by `Coordinates.pin_smul`. Injectivity of `includePoint` now identifies the torus point of the translated coordinates with the transported torus point. Evaluating a character there in the two coordinate systems and cancelling the field automorphism gives equality of values of the two proposed images of the character at every geometric coordinate tuple.

These values separate characters. For each coweight, use the tuple sending a character to $2$ raised to its pairing with the coweight. Distinct integer powers of $2$ are distinct in the rationals, hence in the geometric field. The perfect pairing therefore identifies the characters. Applying this calculation at the inverse automorphism gives the stated action.
