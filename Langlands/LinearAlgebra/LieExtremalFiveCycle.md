# Dimension bound for five extremal Lie elements

`ExtremalFiveCycleDimensionStatement` concerns five extremal elements
\(x_i\) of a Lie algebra over a characteristic-zero field, with indices
in \(\mathbb Z/5\mathbb Z\). It assumes \([x_i,x_j]=0\) for non-neighbors
in the cycle. Their generated Lie subalgebra is finite dimensional and
has dimension at most \(25\).

Take the submodule spanned by the right-nested brackets of consecutive
letters, of lengths one through five and with any starting index.
There are at most \(25\) such vectors. To prove stability under each
\(\operatorname{ad}(x_i)\), rotation reduces the computation to words
starting at \(x_0\). Commuting adjoints move the left letter past
non-neighbors. A repeated letter is reduced by the double-bracket or
triple-bracket identity from `LieExtremalIdentities`. In the last case,
bracketing the full ordered word by its final letter, the derivation rule
splits the word into two terms to which the triple-bracket identity applies.

Induction on the Lie span shows that each of its elements belongs to the
submodule and preserves it under its adjoint action. The inclusion gives
the finite-dimensionality and dimension bound.

This is the dimension argument of Platonov and Rapinchuk, *Algebraic Groups
and Number Theory* (1994), §6.8, Proposition 6.23, printed p. 389. In the
quintic argument the five generators are indexed by successive even powers
of the Galois generator, so commuting with the first conjugate gives the
non-neighbor relations for this order.
