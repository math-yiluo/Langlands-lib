# The quadratic trace Casimir in Witt coordinates

The entry `i, k` of the matrix of enveloping generators is the image of
the matrix unit `E i k`. The element `traceSquare n` is the trace of the
square of this matrix. The matrix-unit bracket relations imply that it
commutes with each generator and therefore lies in the centre of the
enveloping algebra. This is the degree-two instance of the trace
centrality identity `RealJacquetFiniteGeneration.commute_trace_pow`.

In the Witt Iwasawa sum with distinguished coordinates `a` and `b`, the
split coefficient of a matrix `X` is `(X a a - X b b) / 2`. The positive
summand has zero diagonal, and the compact summand has equal entries on
these two diagonal coordinates. In the quotient by
`rankOneQuadraticRemainder`, the product of two matrix generators is
the square of the split generator times the product of their split
coefficients.

The trace sum pairs `E i k` with `E k i`. Only the two distinguished
diagonal units contribute in the quotient. Their coefficients are
`1/2` and `-1/2`, giving `1/2` for the sum of their squares.
`traceSquare_sub_splitSquare_mem` expresses this equality as membership
of the difference in the quadratic remainder.
