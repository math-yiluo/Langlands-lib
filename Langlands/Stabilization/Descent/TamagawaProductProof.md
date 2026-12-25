# Comparing the integral subgroup with the base cylinder

`Langlands.Stabilization.Descent.tamagawaProduct` proves
`TamagawaProductStatement`, the restricted product calculation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.12(6), p. 906.

The full product of the finite $K_i$ is compact. Its image $B$ under the
structure map of the restricted product is compact and open. Intersecting
$B$ with the finitely many open conditions $x_i=1$ for $i\in W$ gives the
open subgroup $K^W$. This subgroup is closed, hence compact as a closed
subset of $B$.

Enlarging $V$ to $W$ adds only unit factors to the product giving
$\mu(B)$. Each tuple of elements of $J_i$ on $W$ extends by the identity
to the restricted product, with all the other coordinates integral. Apply
`Langlands.measure_cylinder_mul_prod` (module
`Langlands.Analysis.Local.FiniteCylinderHaar`), which compares the Haar
masses of two cylinders that differ at finitely many coordinates, to the
continuous evaluation maps, using the singleton at each place of $W$ and
$K_i$ elsewhere. It gives

$$
\mu(K^W)\prod_{i\in W}\nu_i(K_i)=\mu(B)\prod_{i\in W}\nu_i(\{1\}).
$$

The common factor $\mu(B)$ is positive and finite by openness, nonemptiness
and compactness. After cancellation, insert the identity masses. Taking
real values and multiplying factor by factor by the nonzero cardinalities
of the $C_i$ gives the final equality.
