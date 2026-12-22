# Comparing the class spaces of rational and integral roots

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.3, pp. 282–283 extends the properties in II.3.1, pp. 276–279 to
roots scaled by $B$. II.3.4, p. 284 uses the corresponding logarithmic
spaces for a system of functions. `RationalSpaceLawsStatement` gives the
space and class sum comparisons underlying these assertions, in the common
numerator coordinates of `RationalSpace`.

For a positive common denominator $N$ there is a single complex linear
automorphism of local almost everywhere germs given by precomposition with
$t\mapsto t^N$. For every finite set $S$ of numerators, rank $n$ and
integral lattice $J$, it maps `rationalU F N S n J` onto `U F S n J`.
The germ of `rationalClassSum` belongs to the rational space and maps to
the germ of `classSum` with unchanged weights. This includes the signed
Euclidean covolumes with the common factor $2^{-n}$ when both signs occur.

The rational space is finite-dimensional. Restricting $S$ to $S\cap J$
preserves the space of any class $K\subseteq J$. At rank zero the space of
the zero lattice is spanned by the constant one. For $0\notin S$, positive
rank and $J$ a class, a function representing a germ of the class and
power-saving equivalent to a constant must have zero germ and the constant
must vanish. Here the radius is nonnegative, tends to zero and is bounded
near one by a positive multiple of the sum of the residue-normalized
coordinate distances to one. The wall conditions use $S$. The separation
claim concerns one class at a time.
