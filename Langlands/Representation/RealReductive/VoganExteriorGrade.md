# Where a graded alternating cochain can be nonzero

`IsGradedCochain` singles out two properties of an alternating form on the
compact Lie algebra with values in linear maps from a compact type to a
coinduced space. It vanishes when an argument lies in the compact Levi
algebra and satisfies the infinitesimal equivariance identity at the compact
grading point $Z$. The definition uses only this one infinitesimal identity.

Let $D$ be a `BottomTest` at the bottom value $z$ and suppose the coefficient
scalar is $z+s$, where $s$ is the compact nilradical trace. Under the root
geometry hypothesis, `exists_positive_tuple` shows that any nonzero such
form has degree `Q.degree`. It has a nonzero value even after restricting
the arguments to the compact nilradical, the compact type input to the
image of $D.f$, and the coinduced output to evaluation at one.

Indeed choose a compact adjoint eigenbasis with real grades. By alternation
and multilinearity there is a tuple of distinct basis vectors on which the
form is nonzero. Horizontality excludes grade zero. The infinitesimal
identity makes the corresponding linear map shift grades by the sum of the
selected grades. `IsGradingShift.zero_of_lt` bounds this sum below by the
sum of all positive grades. Comparing the contributions index by index in
`selection_of_trace_le` forces equality and selection of precisely the
positive directions. These span the compact nilradical by `part_basis`.
The grading shift recovery formula `IsGradingShift.apply_eq` now implies
the nonvanishing on the restricted inputs and output.
