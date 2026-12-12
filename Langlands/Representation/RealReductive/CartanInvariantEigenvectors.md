# Joint eigenspaces of invariant Cartan operators

Harish-Chandra's finite radial expansion uses the invariant
constant-coefficient equations for the normalized Cartan expression and a
regular infinitesimal character. The algebraic step is to separate the
orbit of the infinitesimal character into joint eigenspaces.

The theorem `exists_sum_joint_eigenvectors_of_invariant_eigen` works in a
module over a commutative algebra with an action of a finite group by
algebra automorphisms. A vector in an eigenspace for the invariant
subalgebra is a sum of joint eigenvectors for the orbit characters if
some operator separates the orbit values.

The monic polynomial formed from the translates of the separating
operator has invariant coefficients. It vanishes at the original
operator. Evaluating its coefficients at the invariant eigencharacter
gives an annihilating polynomial with distinct roots, and the Lagrange
polynomials split the vector into eigenspaces for the separating
operator. The coefficients of `cartanWeightedOrbitPolynomial` are also
invariant when its two families are the translates of two operators.
Evaluating this polynomial on each eigenspace selects the matching
translate of the second operator and yields the full joint eigenvalue.

[Harish-Chandra, *Discrete Series for Semisimple Lie Groups I* (1965),
§12, Lemma 24, p. 269.](https://doi.org/10.1007/BF02391779)
