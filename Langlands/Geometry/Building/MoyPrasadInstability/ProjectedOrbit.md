# A positive cocharacter contracts the projected reduction

The integral Lie vector is the finite sum of its cocharacter coefficients.
Reduction followed by the quotient projection preserves each coefficient's
weight. Over the Laurent test algebra of the algebraic closure, a
coefficient of weight \(n\) therefore contributes a constant vector times
\(T^n\) to the orbit. The equality defining the descended representation
identifies that action with the action of the reductive quotient.

`projected_lieReduction_laurent_coefficient` reads the coefficient of each
exponent as the projected reduction of the corresponding integral weight.
`zero_mem_closure_projected_lieReduction_of_positive_weights` uses this
identity to show that all nonpositive Laurent coefficients vanish.
The Laurent orbit curve then extends to a polynomial curve taking the
value zero at the origin. This gives the geometric orbit-closure step in
Kaletha–Prasad, Proposition 13.6.7.
