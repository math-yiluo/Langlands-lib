# Weyl coordinates on Iwahori-fixed principal series

`Langlands.BaseChange.CyclicPrincipalSeriesIwahoriCoordinatesStatement`
proves that evaluation on inverse permutation matrices is bijective on
the Iwahori-fixed part of a scalar principal series of
\(\mathrm{GL}_{m+1}(F)\). The inducing character is trivial on the
intersection of the upper Borel \(B\) with the integral general linear
group \(K\). The open subgroup \(I\) is the standard Iwahori, the
parahoric of the singleton block shape. The linear map `evaluate` sends
a vector \(f\) to \(w\mapsto f(w^{-1})\) in the space of complex-valued
functions on the permutation group. The inverse in the argument is
the convention used in Waldspurger V.4.

`exists_borel_permutation_iwahori` uses the Iwahori–Bruhat factorization
of \(g^{-1}\) and inverts it to write \(g=bw^{-1}i\).
To prove uniqueness, `permutation_doubleCoset_injective` starts from
an equality between permutation matrices up to a left \(B\)-factor
and right \(I\)-factor. The \(B\)-factor is integral because both
permutation matrices and the \(I\)-factor lie in \(K\). Reduction
modulo the maximal ideal sends both factors to the upper triangular
group. The disjointness of upper Bruhat cells over the residue field
then gives equality of the permutations.

Given a fixed principal-series vector, its covariance on the left
and invariance on the right determine its value at \(bw^{-1}i\)
from its value at \(w^{-1}\). For surjectivity, each prescribed
value gives a compact double-coset section. Its stabilizer in
\(B\) is conjugate by a permutation matrix into \(I\), so it lies
in \(K\) and acts trivially on the scalar. Summing these sections
gives the prescribed values, since each section vanishes on the
other double cosets. `normalizedEvaluateEquiv` uses the same
construction for the normalized unramified principal series, whose
normalized inducing character is trivial on \(B\cap K\).

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, *Canadian Journal of Mathematics* **43**
(1991), V.4, identification by restriction to \(K\) (printed pp. 868–869).
[Article](https://doi.org/10.4153/CJM-1991-049-5)
