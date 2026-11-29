# The degree-zero Fourier kernel and exact tensor

Laumon's Fourier transform tensors the pullback of its input with the
Artin–Schreier sheaf of the pairing (Laumon 1987, (1.1.3.2) and (1.2.1.1)).
`arithmeticFourierKernelSheaf` is this sheaf before the embedding in degree
zero. Its tensor inverse is the sheaf for the inverse character, by the
condensed character-projector theorem `Etale.prop_kernel_lisse`. The order of
the finite field is a unit in the coefficient ring because its image in
`ℚ̄_ℓ` is nonzero. This argument also applies to the trivial character.

`derivedTensorRightSingleIso` identifies derived tensor with a flat module
in degree zero with the functor induced by its exact tensor on sheaves.
It uses the comparison with the left derived tensor functor, exactness,
and symmetry of tensor. `arithmeticFourierKernelTensorIso` applies this
comparison to the arithmetic kernel after including bounded constructible
complexes into the ambient derived category.
