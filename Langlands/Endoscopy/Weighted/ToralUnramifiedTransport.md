# Integral transport through the pinned torus of a Levi

This module specializes `UnramifiedOrbitModel` to the reductive Levi
model of `ToralLeviModel`. It isolates the descent step in the orbit
calculation for Halleck-Dubé, Lemma 16.17(1), pp. 155–156.

For a toral model $A$, let $L$ be the inertia fixed field and $U$ the
integral points of the Levi model over its integers. The condition
`A.IntegralDiagonalization x z` means that some $k\in U$ carries $x_L$
to the specified Lie vector $z$ over $L$.

`closed_map` obtains a closed immersion of the integral torus into the
integral Levi. Maximality descends from the separable closure, and the
relative torus is commutative and reductive. Thus the hypotheses of
`IntegralModel.Hom.isClosedSubgroup_isFibrewiseMaximalTorus` hold.

`integral_transporter` assumes the centralizer of $z$ is represented by
the pinned torus inclusion after extension. The torus model remains
reductive after base change, so it is smooth with connected fibres.
The closed immersion remains closed, giving exactly the preimage of
$U$ on integral points. Applying `integral_transporter_of_common_target`
now gives an integral rational transporter between any two vectors with
integral diagonalizations to $z$.

`integralOrbit_of_diagonalization` assumes that $z$ is integral and that
a transporter $g$ from the distinguished vector $x_L$ to $z$ satisfies
$g\sigma(g)^{-1}\in U$ for each $F$-automorphism of $L$. It further assumes
that each integral vector in the geometric class has an integral
diagonalization to $z$ and that every compact subgroup of its rational
stabilizer is integral. The proof obtains rational existence by
`exists_integral_of_defect`, transitivity by `integral_transporter`, and
the bound on stabilizers directly from the last hypothesis. These are
the three conditions of `RationalLie.IntegralOrbit`.
