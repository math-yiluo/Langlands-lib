# Constant-coefficient differential operators on smooth germs

`SmoothCartesianGerm.symmetricDifferential` interprets a symmetric polynomial
in complexified directions as an endomorphism of the smooth germs at a base
point. It lifts the complexified directional derivations into their commutative
generated subalgebra. A product of symbols therefore acts by the corresponding
word of directional derivatives.

`exists_symmetricDifferential_eval_mul_left` gives a polynomial symbol for
evaluation after multiplying the variable germ by a fixed germ and applying
a constant-coefficient operator. For a word of directions, the Leibniz rule
puts the first derivative either on the fixed germ or on the variable germ.
Induction on the word and linearity give the result for all symbols.

`symmetricDifferential_exponentialGerm` identifies the symbol evaluated at a
linear form with the eigenvalue of its exponential germ. The proof
differentiates the exponential for each generator and extends the equation
through products, sums and constants.

These are differential operator facts used in Harish-Chandra's passage from
invariant operators to radial exponential equations in *Discrete Series for
Semisimple Lie Groups I*, §12, Lemma 24, p. 269. The multiplication identity
allows a smooth factor to be absorbed before evaluating an operator at the
base point.
