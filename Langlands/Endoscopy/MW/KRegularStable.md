# Stable conjugacy across real components on the regular locus

Let $p,q$ be rational points of a real twisted K-triplet. The relation
`K.Conjugate p q` means geometric conjugacy after identifying the components
by the given space isomorphism. The relation `K.Stable p q` requires a
conjugator satisfying (st1) with the frame cocycle correction.
`KRegularStableStatement` asserts that the relations agree if either $p$ or
$q$ is strongly regular.

More precisely, let $i$ be the component of $q$, let $j$ be that of $p$, and
write $x$ for the transport of $p$ into component $i$. If $q$ is strongly
regular, every $y$ with $x=yq y^{-1}$ in twisted space notation satisfies
$$
 y\sigma(y)^{-1}\nabla_{i,j}(\sigma)^{-1}\in I_x
$$
for every Galois element $\sigma$. Here $\nabla$ is the projection of the
simply connected frame cocycle.

This reconciles the regular definition with the semisimple criterion (st1)
in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.7, pp. 85–86. The full stabilizer description at $q$ allows one
to assume regularity on just one side.
