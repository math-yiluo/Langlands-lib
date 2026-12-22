# A regular cocharacter fixed by the twist

The geometric norm coordinates in Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.1.8, pp. 11–12, start with a
pinned torus and a twisted origin. This construction concerns the source
side of the [norm chart](GeometricNorm.md). It gives a family of points
with small centralizer for the strongly regular matching problem of I.2.4,
pp. 34–35.

`NormChart.principal` is the sum of the positive coroots of the pinning.
A pinned automorphism preserves the simple support and carries each
coroot to the one with the permuted index. Transporting a simple-coroot
expansion preserves its coefficient sum, hence the height in the dual
base. The positive coroots are therefore permuted and their sum is fixed.
Every root pairs with the sum as twice its height, which is nonzero.
The generic centralizer theorem and maximal torus centralizer theorem
then identify the centralizer of this cocharacter with the pinned torus.

For a torus point $t$ and origin $e$ the twisted adjoint automorphism at
$te$ is the pinned automorphism followed by conjugation by $t$. On the
torus it still acts by the pinned torus automorphism. It also preserves
the negative Borel, using the induced Borel isomorphism of the pinning
and conjugation inside this Borel. Base change gives the Borel pair in
`TwistedSemisimple`, proving `NormChart.semisimple` for every $t$.

In characteristic zero assume the twist has finite geometric outer
order. Write $\nu$ for `principal`. For each $t$ the cocharacter in the
group given by $\nu$ is fixed by the adjoint automorphism at $te$.
`NormChart.generic_centralizer` applies the matrix perturbation argument
`genericFixed` of [Levi separation](LeviSeparation.md) to that cocharacter.
For all but finitely many scalar parameters $z$ the full fixed subgroup
at $\nu(z)te$ lies in the pinned torus, as an inclusion of subgroup
functors. The exceptional set may depend on $t$.
