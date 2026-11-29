# Arithmetic Fourier transform and Weil realization

`Langlands.Henniart.Laumon.arithmeticFourierWeilComparison` proves
`ArithmeticFourierWeilComparisonStatement`.

For a finite field `k`, a prime `ℓ` distinct from its characteristic and an
additive character with values in `ℚ̄_ℓ`, the Fourier transform on the line
commutes with Weil realization. The comparison uses Laumon's formula
`Rpr'_!(pr^*K ⊗ Lψ(xx'))[1]` in (1.2.1.1), p. 141. Base change in
(1.2.2.9), p. 144, and the use of shifted open extensions in (2.4.2),
pp. 162–163, give the source setting for the compatibility statements.

On the product line, `arithmeticFourierKernelWeilComparison` identifies
the two kernel sheaves as condensed Weil objects. The arithmetic kernel
sheaf is flat, and native tensor with the lisse kernel is exact. Descent to the geometric fibre
and the equivalence of coefficient models carry these two underived tensor
functors to tensor with their respective condensed Weil kernels. The
Frobenius-equivariant isomorphism of the kernels compares the two tensor
functors. Passing to derived functors and restricting to Weil complexes
gives the tensor comparison on the product line.

`FourierWeilAssembly` composes this comparison with inverse image along the
first projection, compactly supported direct image along the second, and
shift. The direct images are compared using the arithmetic compactification
of the second projection and native independence of compactification. Along
a quasi-compact open immersion, the extension-by-zero comparison uses
geometric-fibre base change. The witness for the shifted open extension is
the specified composite of the transform, shift, and extension-by-zero
isomorphisms. Hence its required equality is reflexive.
