# Fixed coefficient bases at arbitrary branches

For a point $o$ on either split marked fibre, `FibrePoint.decomposition` is the subgroup of $\operatorname{Gal}(K/k)$ preserving its deck orbit. Equivalently, $\sigma$ belongs if there is a deck element $\xi$ with $(\sigma,\xi)o=o$. Freeness of deck translations gives uniqueness of $\xi$ for positive pencil exponent. Uniqueness also gives the multiplication rule for the lift `liftDecomposition` into the stabilizer.

For toral generators with linear deck action, `FibrePoint.exists_fixed_basis` gives a basis over $K$ of the space of coefficient vectors, all of whose elements are fixed by the stabilizer under `carry`. Indeed the lift transports the stabilizer action to the decomposition subgroup. The action on coefficients is additive, and multiplication of a vector by $a\in K$ multiplies its transformed vector by $\sigma(a)$. The composition rule is `carry_mul` from `DiagonalOrbitJets`. The result follows by applying `GaloisVectorDescent.exists_fixed_basis` to this semilinear action and using that the lift exhausts the stabilizer.

This derives a basis adapted to one branch at a time. In particular any linear combination of its elements with coefficients in $k$ obeys the stabilizer constraint.
