# A single unramified diagonalizer for the integral orbit

In the unit-discriminant argument for Halleck-Dubé, Lemma 16.17(1),
pp. 155–156, write $L$ for the inertia fixed field in the chosen separable
closure of the local field $F$. Fix `C : LocalLevi π ρ S` and
`A : C.ToralModel`. The reductive integral Levi model `A.levi` embeds
as a closed subgroup of the ambient integral model `C.B`. The pinned
torus inclusion extends to a map `A.map` from a relative torus over the
integers into `A.levi`. This map is a closed immersion by
`LocalLevi.ToralModel.closed_map`.

`A.UnramifiedDiagonalization x Z` means that some $g$ over $L$ takes $x$
to the vector with geometric toral coordinates $Z$, that the target is
integral over $L$, and that $g\sigma(g)^{-1}$ lies in the integral subgroup
for every $F$-automorphism of $L$. Integrality of $g$ itself is unnecessary.

`A.integralOrbit_of_unramified` deduces the integral orbit property from
this condition, regularity of $Z$ and valuation zero of the discriminant
of $x$. In particular there is an integral representative in the rational
orbit of $x$. Integral representatives in the geometric orbit are conjugate
under integral points and their compact stabilizer subgroups are integral.

First `exists_splitting_stage` takes a finite unramified splitting extension
of the relative torus over the integers. Its generic fibre is identified
with the pinned torus by the comparison for the integral model.
`GeometricLie.towerPoint_finite` takes the compositum of this extension
with a finite unramified field of definition of $g$. Both lie in $L$, so
the compositum is still unramified. Functoriality of coefficient points
shows that the geometric diagonalizer is unchanged. Thus
`finiteDiagonalization` supplies a single finite splitting stage. By
`FiniteDiagonalization.of_geometric` the same stage works for all geometric
conjugates. Applying `integralOrbit_of_finite` now gives the conclusion.
