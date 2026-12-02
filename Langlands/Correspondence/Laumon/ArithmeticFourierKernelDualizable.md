# The arithmetic Fourier kernel is dualizable

The module `Langlands.Correspondence.Laumon.ArithmeticFourierKernelDualizable` proves that the
arithmetic Fourier kernel `Lψ(xx')` on `A × A'` over a finite field `k`, with coefficients
`ℚ̄_ℓ` (`Profinite.padicAlgClRingObj ℓ`), is a dualizable object, as a sheaf of modules and as a
complex placed in degree zero, and that so are all its derived pullbacks. Classically this is the
statement that the lisse Artin–Schreier sheaf of rank one is invertible for the tensor product,
with inverse the sheaf of the inverse character.

## Results

- `isDualizable_arithmeticFourierKernelSheaf ψ`: the sheaf `arithmeticFourierKernelSheaf ψ` of
  `Langlands.Correspondence.Laumon.WeilTensorDegreeZero` is dualizable. It is the condensed
  Fourier kernel `condensedFourierKernel` of the Weil conjectures package for the character
  `condensedFourierCharacter k ℓ ψ` and the standard pairing on `A × A'`. The cardinality of `k`
  is a unit in `ℚ̄_ℓ` and `ℚ̄_ℓ` is an admissible coefficient ring, so the last branch of the
  kernel package `Etale.prop_kernel_lisse` of the Weil conjectures package applies; its
  tensor-inverse clause
  gives an isomorphism of the tensor product of the sheaf with the sheaf of the inverse character
  onto the unit. An object with a tensor inverse on both sides (the second by the braiding) is
  dualizable (`isDualizable_of_tensorIso`).
- `isDualizable_arithmeticFourierKernel ψ`: the kernel `arithmeticFourierKernel k ℓ ψ`, the sheaf
  placed in degree zero, is dualizable in the derived category. It is isomorphic to the image of
  the single complex in degree zero under the localization functor, and a bounded complex whose
  terms are dualizable has dualizable image (`DerivedCategory.isDualizable_Q_obj`); the term in
  degree zero is the sheaf itself and the other terms are zero.
- `isDualizable_upperStar_arithmeticFourierKernel ψ q`: for every morphism `q : Y ⟶ A × A'`, the
  derived pullback of the kernel along `q` is dualizable, since the derived pullback is a
  monoidal functor and monoidal functors preserve dualizable objects (`IsDualizable.map`).
