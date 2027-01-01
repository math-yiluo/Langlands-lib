# Twisting and the projected stabilizer

Choose a representative $z$ of the given double coset using the ordinary
intersection geometry `representedGeometricLemmaGeometry`. Write $I$ for the
intersection datum. The target parabolic of $I$ is in the Levi of $C$. On
rational points it equals the image of the orbit stabilizer under the chart
projection, by `map_stabilizer_eq_targetParabolic` and
`mem_targetParabolicPoints_leviPointsEquiv`.

The two chart adjoint actions preserve their respective parabolics. Thus the
map $z\mapsto z_D\alpha_M(z)z_C^{-1}$ respects double cosets. In a fixed coset
we can write $zwz_C=d z_D\alpha_M(z)$ with $w\in P_C$ and $d\in P_D$.
The automorphism $\operatorname{Ad}(wz_C)\alpha_M$ carries the stabilizer of
$z$ onto itself. Indeed, after conjugation by $z$ this is the automorphism
$\operatorname{Ad}(d z_D)\alpha_M$, preserving $P_D$. Projecting in both
directions proves invariance of the target parabolic under the twisted action
with origin $l_C(w)$.

Suppose a chart $Q$ has this parabolic and its origin lies in the left coset
of $l_C(w)$ by the parabolic. Lift the discrepancy to $p$ in the stabilizer,
replace $w$ by $pw$ and absorb $z p z^{-1}$ on the inducing side. Finally write
$z=a x b$ in the original double coset. Substitution gives `OrbitBase` at $x$,
with inducing translator $a^{-1}(z p z^{-1})d\operatorname{Ad}(z_D)\alpha_M(a)$.
This avoids transporting the original compact induction or its endomorphism.
