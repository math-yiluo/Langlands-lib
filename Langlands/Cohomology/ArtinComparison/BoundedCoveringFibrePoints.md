# Complex fibres of a finite algebraization of a covering

Suppose a surjective covering with finite fibres has a bounded holomorphic
algebra on the ambient space. Let \(q\colon Y\to X\) be an affine morphism
over the covering locus and suppose `FiniteGAGAComparison` identifies its
fibres with the complex residue-field fibres of that algebra. For a complex
point \(x\) in an affine open \(U\subseteq X\),
`boundedCoveringComplexFibreEquiv` gives a bijection from the covering
fibre at \(x\) to the complex points of \(Y\) over \(x\).

The comparison and `boundedCoveringFibreEquiv` identify the algebraic
fibre ring with the algebra of complex-valued functions on the finite
covering fibre. Its characters are the coordinate evaluations. Indeed,
the indicators of the individual elements sum to \(1\), so a character
is nonzero on some indicator. Multiplying a function by that indicator
and cancelling its character value shows that the character evaluates
at the corresponding element. Evaluations at distinct elements are
distinguished by the indicators.

The equivalence `complexAffineFibreCharacterEquiv` turns these characters
into points. The theorem `boundedCoveringComplexFibreEquiv_eval` shows
that evaluating a section on \(q^{-1}U\) at the resulting point equals
evaluating its comparison section at the original point of the covering.
This follows from the comparison's compatibility with germs and the
evaluation formula for the bounded holomorphic fibre.
