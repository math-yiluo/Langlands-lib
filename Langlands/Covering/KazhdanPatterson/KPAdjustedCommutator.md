# Determinant adjustment for the Kazhdan–Patterson commutator

`KPCommutatorData H` packages a skew-symmetric bimultiplicative pairing $H$ on
$F^\times$, supplied as a parameter, with centrality of the type A Steinberg
kernels and a choice of kernel characters in all ranks. Each character sends
the torus defects to $H^{-1}$. A common exponent of the coefficients is
required to be nonzero in the field.

For the resulting cocycles $\sigma_r$ with determinant twist parameter zero,
`KPCommutatorData.adjusted` is the function

$$ B_r(g,h)=\frac{\sigma_r(g,h)}{\sigma_r(h,g) H(\det g,\det h)}. $$

Its origin is the block formula `blsBlockFormula` and the explicit diagonal
commutator `torusCommutatorPairing_eq`. On commuting pairs the quotient of
cocycle values is the commutator of arbitrary lifts. Its determinant adjustment
is designed to cancel the interactions between distinct blocks. Indeed `blocks`
expands the two block cocycles into their internal products and torus factors.
The quotient of the torus factors is $H$ on the total determinants divided by
the product of $H$ on corresponding block determinants. Using
`determinant_leviEmbedding_eq_prod` gives the product of the adjusted pairings
on the blocks. This identity holds for all pairs in the same standard Levi.

`swap` expresses skew symmetry. The centralizer character gives `mul_right`,
and swapping gives `mul_left`. These multiplicativity laws require each factor
to commute with the argument being held fixed. For commuting pairs, `conj`
uses centrality of the lifted commutator and invariance of the determinant
under conjugation. Finally `diagonal` records the torus formula, and `scalar_left`
uses `scalarCommutatorCharacter_eq` to give $B_r(aI,g)=H(a,\det g)^{-1}$.
