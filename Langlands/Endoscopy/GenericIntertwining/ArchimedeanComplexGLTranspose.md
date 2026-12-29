# Transpose-inverse pullback of complex Hilbert GL parameters

For changes of GL blocks in the Levi description of AGIKMS §1.7, consider
the action $g\mapsto\pi((g^{\mathsf T})^{-1})$ on the given complex GL
representation space. `complexTranspose` implements this pullback.
`IsComplexHilbertParameter.transpose` proves that if $\pi$ is irreducible
and unitary with parameter $(\chi_1,\ldots,\chi_n)$, this action has
parameter $(\chi_n^{-1},\ldots,\chi_1^{-1})$.
`IsBoundedComplex.transpose` proves preservation of boundedness. The
comparison concerns pullback on the given Hilbert space. It makes no
identification with a representation on the continuous dual space.

The calculation is derived from the following properties of the substitution
and of principal series. Transposition is smooth by the continuous real
linear map on matrices and the open embedding of the units. Compose with
inversion. On the unitary compact subgroup this gives `compactIota`.
`differential_of_exp` applies the chain rule to the substituted matrix
exponential at zero. Inverse transpose sends $\exp(tX)$ to
$\exp(-tX^{\mathsf T})$, so its real differential is $X\mapsto-X^{\mathsf T}$.

For a list of length $n$, `reverse_inverse_character` applied to the reversed
list gives the position-character identity for
`ComplexTransposeStandardDuality.twistEquiv`. This equivalence of
compact-finite principal series uses the long permutation on the left and
inverse transpose in the argument. Its compact and Lie formulas agree with
the preceding calculations. The scalar character is trivial and its
derivative vanishes. Inverting characters negates real exponents, so
reversal restores Langlands order. With these identities,
`IsComplexHilbertParameter.change` transports the original nonzero
standard intertwiner to a function block for the pulled-back action.
