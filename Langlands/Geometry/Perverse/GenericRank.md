# Generic rank in the middle perverse heart

For a reduced irreducible scheme $X$ of dimension $d$ and finite type over
a finite field or its algebraic closure, take $\ell$ invertible on $X$.
The functor `genericFiber` evaluates ordinary cohomology in degree $-d$ at
the chosen geometric point over the generic point of $X$. Its dimension is
`genericRank`.

`GenericRankStatement` says that this functor has finite-dimensional values
and takes short exact sequences in the middle perverse heart to short exact
sequences of vector spaces. The rank is additive in these sequences, and
rank zero is equivalent to vanishing after restriction to some nonempty
open subscheme.

This is an internal form of the generic calculation for the finite-length
argument in Beilinson, Bernstein and Deligne, *Faisceaux pervers* (1982),
4.3.1–4, pp. 112–113. Measuring the dimension at the generic point gives
a numerical induction parameter even for perverse sheaves which are lisse
up to shift only after shrinking the scheme.
