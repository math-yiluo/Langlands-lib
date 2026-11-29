# The arithmetic Fourier kernel in the Weil realization

For a finite field `k`, a prime `ℓ` distinct from its characteristic, and
an additive character `ψ : k → ℚ̄_ℓ`,
`arithmeticFourierKernelWeilComparison` identifies the condensed Weil
realizations of `arithmeticFourierKernelSheaf ψ` and `fourierKernel ψ`.
The comparison is on the product line `fourierPlane k` before either
kernel is placed in degree zero.

`arithmeticFourierKernelWeilComparisonOnPair` compares the two character
sheaves pulled back along the standard pairing. The Lean proof transports
that isomorphism along equality of the two presentations of the product
line. It keeps the structure map and both sheaves in the data being
transported so that the isomorphism retains its Frobenius compatibility.
It then transports the arithmetic character sum to the given `Fintype k`
instance by uniqueness of that instance. The kernel is the pairing
pullback in Laumon (1987), (1.2.1.1), p. 141.
