# Sobolev control of the continued weight by complex circle estimates

Fix a linear real reductive group, a Cartan-adapted orthonormal basis as in
`InfinitesimalBound.IsAdapted`, and a unitary admissible Hilbert representation.
`CircleSobolevStatement` provides the isotypic projections and the eigenvalues
$c_i\ge1$ of the shifted compact Casimir $z=1-\sum_{Y_a\in\mathfrak k}Y_a^2$
on their smooth ranges. The sum uses the signs of the adapted basis to select
the compact directions.

Use the finite root data, paired scalar factors, and analytic unitary maps on
the compact types of `ContinuedWeightStatement`. In particular the maps obey
the rank-one transition law. Fix a base point $x$ on the unitary axis and a
regular direction $\xi$. On each type $i$, suppose the chamber numerators
`canonicalBlock` with both outer factors equal to the identity, restricted to
$t\xi$ at the base point $x$, extend from the punctured real germ to analytic
functions on a neighborhood of the closed complex disk of radius
$(L c_i^m)^{-1}$, with $L>0$. Suppose the norm on that circle is at most
$C_S c_i^n$ for chamber $S$, with $C_S\ge0$ and $m,n$ natural numbers.

Write $d$ for the relative dimension. Set

$$
q=n+md,\qquad b=L^d\sum_S |\theta_S(\xi)|^{-1}C_S.
$$

The result constructs a closed weight $W$ with maximal graph given by the
block equations for `continuedWeight`, including at singular base points.
It satisfies `FiniteSobolevBound` with $z^q$ and constant $b$. Every smooth
vector belongs to its domain, and there is a bounded operator $T$ of norm at
most $b$ such that $Wv=T\,d\pi(z^q)v$ for all smooth $v$.

This is a reduction for the estimate in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2, pp. 470–471,
(2). Homogeneity of the chamber denominators accounts for the exponent $md$.
Orthogonality permits the use of the same constant across all types. The
circle estimates are inputs. The result does not provide those estimates
for standard intertwining integrals or claim uniformity in $x$ of $L$ or $C_S$.
