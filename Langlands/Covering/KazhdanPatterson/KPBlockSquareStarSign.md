# Limiting quadratic signs under translation by block scalar squares

Fix a characteristic-zero nonarchimedean local field $F$, a positive rank $r$, and a positive even exponent $n$. Let $z$ be a block scalar with pairwise distinct scalar values that are squares in $F^\times$. Let $s\in\mathrm{GL}_r(F)$ be semisimple in the left regular representation with $z\in F[s]$.

`kpBlockSquareStarSign` proves `KPBlockSquareStarSignStatement`. Suppose the star sign equals $c$ near $z^{-1}s$ on matrices with regular semisimple $n$th power. Then the same holds near $s$ with the same $c$.

This internal translation argument first compares $x$ and $zx$ for $x$ in the block Levi when both powers are regular semisimple. By `kpStarSign_leviEmbedding`, the sign is a product of block signs and pairwise quadratic Hilbert symbols of determinants. The block signs are unchanged by the scalar law because each scalar is a square. The determinants also change by squares, preserving all pairwise symbols.

Now take $g$ near $s$ commuting with $z$ and with regular semisimple power. The power of $z^{-1}g$ can be singular in the sense of regularity. On the affine matrix line from $z^{-1}g$ to $g$, the resultant of the characteristic polynomial of the $n$th power and its derivative is nonzero at the second endpoint. Choose a unit $x$ arbitrarily close to the first endpoint avoiding the finitely many zeros. It still commutes with $z$, hence lies in the Levi by distinctness of the scalars. Choose it close enough that $x$ has sign $c$ and $zx$ has regular semisimple power and the same sign as $g$, using `kpStarSign_eventually`. The block comparison gives the result at $g$.

Finally, elements of the semisimple slice at $s$ commute with $s$, hence with $z$ by polynomiality. The conjugation invariance of the regular-power condition and of the sign permits `kpEventuallyOfSlice` to extend the conclusion to an ambient neighborhood.
