# Rational conjugacy from the split levels and the local class

Write $c=(J,1)$ with $J$ the quarter turn. Let $x$ be a rational point of
$SL_2\times SL_2$ over $\mathbb Q$, and let $S$ be a finite set of places
containing the real place. Assume that the tuples of localizations of $x$
and $c$ at $S$ are conjugate and that an adelic element conjugates $x$
into the split levels away from $S$. Then `isConj_c_of_levels` shows that
$x$ and $c$ are conjugate over $\mathbb Q$. This is the arithmetic
calculation for the rational index and level indicator in Arthur,
*A stable trace formula II*, §1, (1.4), for this particular product.

1. Evaluating the tuple conjugator gives conjugacy after scalar extension
   to each completion at $S$. The second projection `secondMatrix` commutes
   with scalar extension. Its value after extension is conjugate to the
   identity, hence equal to it. Injectivity on entries gives equality to
   the identity before extending scalars.
2. At the infinite place, the ring isomorphism from the completion to
   $\mathbb R$ sends the first matrix to the ordinary real scalar extension,
   since the homomorphism from $\mathbb Q$ is unique. This gives real
   conjugacy to $J$.
3. At every finite place of $S$ the first matrix is conjugate to $J$,
   which is integral. At all other finite places the [level
   calculation](RotationLevels.md) supplies integral conjugates. The
   [local criterion](RotationLocal.md) now yields rational conjugacy for
   the first matrix.
4. Pairing a rational conjugator of the first matrix with the identity
   gives the conjugator for the two sections under the coordinate
   equivalence.
