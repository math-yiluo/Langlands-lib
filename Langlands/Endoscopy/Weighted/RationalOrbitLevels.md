# Stabilizers and compact labels of rational orbit cells

This is a group-theoretic consequence of the orbit description in
`RationalOrbitCells` and the compact centralizer quotients in `CompactCellLabels`.
Fix a rational chart, a class $c$ with representative $x_c$, and its transporter
$t_c$. Write $e$ for extension of group elements and $i:J\to G$ for the embedded
centralizer of the geometric base point. For $z$ fixing $x_c$ there is a unique
$\theta_c(z)\in J$ with
$$
i(\theta_c(z))t_c=t_c e(z).
$$
Indeed the two elements $t_c$ and $t_ce(z)$ have the same inverse image of the
base point, so `move_iff` gives existence and injectivity of $i$ gives uniqueness.
Cancellation gives the homomorphism `conjugate`, injective when $e$ is injective.

The sample of $g$ is $t_ce(g)$ modulo the fixed integral level. Its stabilizer
in $J$ is `sampleLevel`. In `sampleLevel_eq` a stabilizing element $a$ satisfies
$i(a)t_ce(g)=t_ce(gk)$ for some rational level element $k\in K$ by the chart's
fixed-level property. Equality in the geometric orbit descends to the rational
orbit by injectivity of the lift, so $gkg^{-1}$ fixes $x_c$. Cancellation gives
$a=\theta_c(gkg^{-1})$. Conversely, for any $z$ fixing $x_c$ with
$g^{-1}zg\in K$, the defining equation for $\theta_c$ shows it fixes the sample.
Thus the sample stabilizer is exactly the image of the rational coset stabilizer.

Suppose $K$ is the level of a unit coset model and $T$ is its maximal compact
centralizer subgroup. The rational coset stabilizer lies in $T$, so its image
lies in $\theta_c(T)$. For injective $e$, the isomorphism from $T$ onto this
image preserves and reflects the coset relation by the stabilizer formula.
`compactEquiv` therefore identifies the model's `CompactOrbit g` with the
quotient of $\theta_c(T)$ by the sample stabilizer. Its relative index equals
the cardinal of this finite nonempty label set and is nonzero.
