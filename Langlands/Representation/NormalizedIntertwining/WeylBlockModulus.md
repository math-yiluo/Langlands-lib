# Block modulus factors for Weyl exchange

For a Levi element \(m\), `orderedBlockModulus` is the determinant
ratio \( |\det m_i|^{n_j}/|\det m_j|^{n_i}\) for the ordered pair
\((i,j)\). The determinant norms use the local field's normalized
absolute value. `forwardInversionModulus` multiplies these ratios on
the inverted upper pairs of the permuted shape, evaluated at the
reindexed Levi element.

Sorting the two reindexed indices gives a bijection from upper pairs
of the permuted shape to upper pairs of the source shape. The ratio
is unchanged when reindexing preserves the order and is inverted
otherwise. Taking the product gives the target Levi modulus as the
source Levi modulus times the square of the forward inversion
modulus. Taking nonnegative square roots gives
`halfModuli_mul_forwardInversionModulus`, which equates the target
modulus with the inversion modulus times the product of the
two half-moduli.

## Provenance

The determinant ratios are the individual factors of `leviModulus`
in `Langlands.Group.GL.BlockModulus`. The computation uses its upper
pair product formula from `Langlands.Group.GL.BlockModulusHaarProof`
and the Levi reindexing of
`Langlands.Representation.NormalizedIntertwining.WeylIwasawa`.
