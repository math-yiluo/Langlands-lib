# Field conjugation on complex Hilbert GL blocks

For a complex GL factor in the Levi description of AGIKMS §1.7,
`fieldConjugation` pulls back the Hilbert action along entrywise complex
conjugation. `IsComplexHilbertParameter.conjugate` proves that a parameter
of the resulting action is obtained by precomposing every character
$\chi$ with $z\mapsto\bar z$. This negates the angular weight and keeps the
complex exponent. Boundedness is therefore preserved.

The proof uses the real-linear matrix map and the pullback of functions in
`ComplexStandardModuleConjugation`. The matrix map commutes with the
exponential by the formulas for transpose and conjugate transpose.
`differential_of_exp` thus gives entrywise conjugation as the differential.
`conjugateEquiv` is a complex-linear equivalence on compact-finite functions.
It changes the argument of a function and leaves its values untouched.
Its inverse uses the same operation, since applying it twice restores both
the list and the function. The compact equivariance follows from
multiplicativity, and `rightDerivative_conjComp` supplies the Lie identity.
The unchanged real exponents preserve Langlands order, so
`IsComplexHilbertParameter.change` applies.

For the signed block change in a real unitary Levi,
`IsComplexHilbertParameter.conjugateTranspose` composes this result with
the inverse-transpose comparison. `conjugateTranspose_action` identifies
the resulting operator on the original Hilbert space with
$\pi((g^*)^{-1})$. The parameter is the reversed list of characters
$z\mapsto\chi(\bar z)^{-1}$.
