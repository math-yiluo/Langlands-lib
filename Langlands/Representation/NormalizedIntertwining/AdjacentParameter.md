# The parameter slice and difference of an adjacent exchange

`adjacentSlice i` places a single varying parameter at block \(i\), with all
other parameters zero. For distinct \(i,j\), the map `adjacentDifference i j`
sends \(s\) to \(s_i-s_j\) and is a left inverse of this slice.

The character maps for these two operations are induced by continuous
homomorphisms on the field units. The slice restricts the evaluation to the
\(i\)-th coordinate. The difference evaluates a character at a tuple with
\(y\) at \(i\), \(y^{-1}\) at \(j\), and ones elsewhere. Both homomorphisms
preserve the common norm kernels. The exponential formula for
`parameterCharacter` gives the corresponding identities at `parameterPoint`.

The evaluation generators of `unramifiedRegularFunctions` give the algebra
map `pullbackRegularParameter`. The pullback of a generator is the evaluation
at the image of its argument. Pulling back each scalar coefficient in a
finite vector expansion preserves vectorwise polynomiality of operators.
