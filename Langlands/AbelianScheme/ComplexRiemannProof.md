# Riemann's theorem for complex abelian schemes

`complexRiemann` proves the algebraization and full faithfulness assertions
of `ComplexRiemannStatement`. For algebraization, `complexTorusUniformization`
gives an abelian scheme and a holomorphic uniformization with the given
kernel. The lift through the chosen exponential is a complex linear
equivalence of covering spaces, and `map_uniformizationEquiv` identifies
the image of the given lattice with the period lattice of that exponential.

For full faithfulness, `complexHomAlgebraicity` supplies an algebraic
homomorphism whose map on the complex points agrees with the prescribed
linear map on the covering spaces. The action on exponentials determines
its coordinate Lie differential. Equality of these differentials gives
equality of homomorphisms by surjectivity of the exponential and detection
of the homomorphisms on complex points.
