# The character action and reduction mass of a labelled centralizer

This comparison combines the tame coordinates of Waldspurger,
*Endoscopie et changement de caractéristique*, §1.3, preprint p. 7, with
the successive reductions in *Endoscopie et changement de caractéristique,
intégrales orbitales pondérées*, §7.1, pp. 1809–1811. It concerns the
centralizer measure in the first paper, §3.1.1(1), p. 29.

Fix an ambient based datum $D$, a Levi root subset $S$ and a common
action $\rho$. Use a tame frame $B$ with residue coordinates in a finite
field $k$ and a grading $P$. Suppose an absolute quotient map $\pi$ and
a residue quotient map $\pi_0$ satisfy `B.MatchesQuotient`. Take a regular
point $X$ over the framed tame extension, a full graded label $l$ for
$X$, and a character chart $e$ satisfying `ToralChart` for the geometric
point of $X$. Assume the ambient Weyl order is invertible in $\bar k$.

`LabelLatticeActionStatement` is conditional on `TameOperatorStatement`,
`TameEquivarianceStatement` and `ToralAlgorithmStatement`. For each tame
operator $\tau=(\gamma,\zeta)$, there is a unique Levi Weyl element $w$
such that the list is fixed by the combined change
$$
  (r,Z)\longmapsto
  (r,\tau_r\circ Z\circ a^{-1}),\qquad
  a=w\,\rho(\pi_0\gamma)
$$
on the character lattice. Here $\tau_r$ is `τ.onGrade r`.
For every absolute element restricting to a realization of $\tau$, the
fixed list test for $w$ is equivalent to its lattice action in $e$ being
$a$.

`labelInertia S l` collects these lattice maps for $\gamma=1$. It equals
the image of absolute inertia. Its common fixed subspace after extension
to $\mathbb Q$ is `labelInertiaFixed S l`. If the dimension is $d$, then
`reductionMass e` equals `labelMass S l`, namely $(\# k)^{-d/2}$.
For any `HasOrbitLabel` relation between the orbit of $X$ and a graded
orbit $z$, the same mass is `labelOrbitMass z`. Thus a common orbit
gives the same mass over either field even with different representatives.
Existence of charts and matching labelled parameters is a separate input.
The comparison concerns the positive subgroup only.
