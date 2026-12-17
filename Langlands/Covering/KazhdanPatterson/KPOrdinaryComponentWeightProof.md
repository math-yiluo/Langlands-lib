# Recovering an ordinary discrete weight from one test tuple

`kpOrdinaryComponentWeight` proves `KPOrdinaryComponentWeightStatement`.
For each local representation the character distribution is nonzero by
character separation. Dividing a test with nonzero trace by that trace
produces the tuple $f^0$ independently of the operator $L$.

Restrict the canonical action to the irreducible closed summand $P$. The
occurrence maps take values in $P$. A splitting of each adelic element
into a local factor and a factor commuting with the local group gives
`OccurrencesSeparate` for the restricted action. Here the local factor is
transported to matrix coordinates using the chosen isomorphism between
completions. Distinct local actions commute.

The orthogonal projection to $P$ intertwines the ambient and restricted
actions. Passing it through each test integral and then through the finite
product identifies the compression of $T(f)L$ with the restricted test
product times the compression of $L$. The latter compression commutes with
each local action. Since $P$ lies in the discrete spectrum, the trace-class
assumption passes to the compression to $P$.

Now `exists_kpFiniteTestProduct_trace` expresses this trace as a constant
independent of $f$ times the product of character distributions. At $f^0$
the product equals one, identifying the constant with the claimed weight.
