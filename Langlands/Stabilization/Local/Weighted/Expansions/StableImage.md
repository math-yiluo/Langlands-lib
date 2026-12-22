# Detecting the stable image by restriction of tests

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.5, pp. 285–286, and III.7.6(i), pp. 405–406, concern the stable
values of the recursively defined coefficients $\sigma_J$. With Haar
measures fixed, `StableImageStatement` gives a linear algebra criterion for
this image condition in the coordinates of `Sigma`.

Let $A.Q$ be the Levi test space, $p$ the filter specifying a semisimple
fibre, $s$ the rows of stable sums, and $r:T\to A.Q$ the restriction of
ambient tests. Write $D$ for the geometric distributions on the fibre,
$D^{\rm st}$ for the stable subspace and $K$ for the kernel of induction.
The canonical map
$$
 D^{\rm st}/(K\cap D^{\rm st})\longrightarrow D/K
$$
is injective. Tensoring on the left with a finite-dimensional complex space
$V$ gives another injection, `stableCoefficient`. The intended $V$ is the
space `rationalU` of logarithmic germs for a fixed class $J$.

A tensor in $V\otimes(D/K)$ belongs to this image if and only if its
$V$-valued evaluation on $t$ vanishes whenever $rt$ is the sum of a test
vanishing along $p$ and a test killed by all stable sums. Equivalently,
$rt$ belongs to `vanishing A p ⊔ stableKernel A s`. For any complex vector
space of inputs and any linear coefficient map $\sigma$ into the ordinary
tensor quotient, this test condition on every value is equivalent to the
existence of a unique linear lift through `stableCoefficient`.

This criterion follows from duality of subspaces and exactness over a
field. The statement allows arbitrary test restriction and stable rows.
Showing the test condition for `sigmaJ` itself requires further information
on the weighted orbital integrals and their descent.
