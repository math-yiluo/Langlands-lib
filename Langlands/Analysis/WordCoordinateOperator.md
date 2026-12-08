# Coordinate operators from word combinations

`wordCoordinateOperator` takes a finite complex linear combination of
words in real vector fields on Euclidean space and an order bound `r`.
It sums the recursive coefficients of the words against their complex
weights and retains the coordinate derivatives of orders at most `r`.
The coefficients are smooth on any open set on which all the vector
fields are smooth.

Let \(S\) be open and suppose the input \(u\) and every field \(V_i\)
are smooth on \(S\). Let \(A\) be a family of functions indexed by words
with \(A([])(x)=u(x)\) and
\(A(i::w)(x)=D(A(w))(x)[V_i(x)]\) for \(x\in S\).
If every supported word has length at most `r`,
`wordCoordinateOperator_action` identifies the coordinate expression
on \(u\) with the weighted sum of the \(A(w)\) at each point of \(S\).
It applies `vectorFieldWord_expansion` to each word and interchanges
the finite sums.

For words in the support of common length `r`,
`wordCoordinateOperator_principalSymbol` pairs the highest-order
coefficient of each word with the real covector. The resulting product
of the covector values on the fields extends linearly to a scalar
evaluation of the word combination.
