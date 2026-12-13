# Left inverses of scalar shifts in countable dimension

For a unital $K$-algebra $A$, `HasLeftResolvents K x` means that $x-c$ has
a left inverse for every nonzero scalar $c$. Here $K$ is a field and the
algebra may be noncommutative. If $K$ is uncountable and $A$ has at most
countable dimension, such an $x$ is algebraic. If in addition $K$ is
algebraically closed, $x$ is nilpotent.

## Proof and consequences

The linear independence calculation adapts the argument of Mathlib's
`Transcendental.linearIndependent_sub_inv` to one-sided inverses. Given a
finite relation among the chosen left inverses, multiply it on the right
by the evaluation at $x$ of the product of the linear denominators. Each
term cancels its own denominator by putting that factor first in the
polynomial ring before evaluating. If $x$ were transcendental the resulting
polynomial would be zero. Evaluating it at each scalar of the relation
forces all coefficients to vanish. An independent family indexed by the
nonzero scalars would exceed the dimension bound.

For the nilpotence assertion, factor an annihilating polynomial over the
algebraically closed field. For each nonzero polynomial that splits, some
power of $x$ is a left multiple of its evaluation at $x$. This follows by
induction on products of constants and monic linear factors. In combining
factors, powers of $x$ commute with evaluated polynomials. Applying this
observation to the annihilator gives a vanishing power.

* The left inverse criterion for the Jacobson radical provides all the
  required left inverses, so `isNilpotent_of_mem_jacobson` shows that each
  element of the radical is nilpotent.
* For a simple $A$-module of at most countable dimension over $K$, evaluation
  at a nonzero vector embeds the endomorphism division algebra linearly
  into the module. Any nonscalar endomorphism would have all the required
  inverses and hence would be nilpotent, which is impossible for a nonzero
  element of a division algebra. This proves `endomorphism_scalar_of_countable`.
