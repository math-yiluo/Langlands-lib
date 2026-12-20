# Aligning two integral twisted points

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, a surviving representative can first be moved on the
left by a rational element to make its target integral. A change
on the right by the neutral centralizer then preserves that target.
`UnramifiedTwistAlignmentStatement` isolates an integral version of
the second change for the group in which the twists are taken.
It uses the component calculation of Waldspurger, *L’endoscopie
tordue n’est pas si tordue*, manuscript §5.7,
pp. 65–68, and the integral setting of §5.11, p. 71.

Work over a nonarchimedean local field of characteristic zero with a
connected reductive group, a reductive integral model and
`WaldspurgerGroupBound`. The data `T` include a twisted origin
preserving the model, a rational point $\eta$ acting by an automorphism
of order dividing an integer prime to the residue characteristic,
and its neutral fixed group. Suppose $\eta$ is integral. Let $y$
belong to the twist locus for $I_\eta=Z^\theta G_\eta$, and suppose
$y\eta y^{-1}$ is integral as well.

The conclusion asks for $d\in G_\eta(\bar F)$ such that $k=yd$
belongs to the integral subgroup over the maximal unramified
extension, carries $\eta$ to the same point, and satisfies
$\sigma(k)^{-1}k\in Z^\theta$ for every Galois element. Centrality
here is in the group acting on the twisted space. In the Levi
application that group is $M$. There is no claim of centrality
in a larger ambient group.
