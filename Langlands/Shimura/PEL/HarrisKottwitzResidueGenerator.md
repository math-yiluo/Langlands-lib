# Descent of a geometric cyclic vector

Let a ring act by matrices over a finite field $k$, with the set of action matrices stable under scalar multiplication by $k$. Suppose a vector $v$ over an algebraic extension $L$ has spanning orbit. `residueGenerator` chooses a vector over $k$ whose orbit is the entire module.

The coordinates of $v$ generate a finite extension $F$ of $k$ inside $L$. Choose an $F$-linear retraction from $L$ to $F$ and take its coordinates in a $k$-basis $b_i$ of $F$. For every entry $v_t$, the projection of $cv_t$ equals the projection of $c$ multiplied by $v_t$. Thus the projected coordinates of any scalar multiple of an orbit vector are obtained by acting on the coordinate tuples of the vectors $b_i v$. The action absorbs the coefficients of the projected scalar by the scalar stability hypothesis. Addition gives the same conclusion for the whole span.

These tuples consequently generate the power indexed by the basis, as the coordinate projection is surjective. `finiteGenerator` from `HarrisKottwitzFiniteGenerator` then gives the desired vector. This descent step allows one to work with split matrix actions over a geometric residue field.
