# Clopen projections on compact orbit coinvariants

The module constructs the projection system for `trace_of_cuts` on the precise
coinvariants in `OrbitTrace`. It needs the geometric data `OrbitBase`. Write
$P_C,P_D$ for the original parabolics and $P_Q$ for a parabolic in the Levi
of $C$. Write $l_C$ for the Levi projection. The base consists of $b,w\in P_C$
and $d\in P_D$ with

$$
l_C(b^{-1}\operatorname{Stab}(x)b)\subseteq P_Q,\qquad
l_C(w)=z_Q,\qquad xbwz_C=d z_D\alpha_M(xb).
$$

## Projections

For a clopen left $P_Q$-invariant set $S$, cut the section at $q$ by the
indicator of $l_C(b^{-1}q)\in S$. The stabilizer condition makes this an
indicator on the quotient for compact induction. Intersect there with the
projected support of the section, which is compact and clopen. The resulting
compact clopen cutoff gives the same function and produces a vector of compact
induction. Pointwise formulas give linearity and the identities for intersections,
unions, the empty set and the whole space.

Right translation moves the indicator by the Levi component of the translator.
Thus it commutes with radical translation and descends by the universal property
of coinvariants. The covariance identity for the descended operators is unchanged
by the scalar normalization of the action. The compact representatives required
for `Cuts` come from the ordinary Iwasawa decomposition of the smaller chart.

## The twist

Let $\theta_C=\operatorname{Ad}(z_C)\alpha_M$ and define $\theta_Q$ similarly.
The chart identities on the Levi and radical show that $\theta_C$ maps $P_C$
onto itself and induces $\alpha_L$ on the Levi quotient. For each $q$, choose
$a\in P_C$ with

$$
\theta_C(a)=w^{-1}b^{-1}q\,i_C(z_Q).
$$

Then $p=ba$ satisfies $xq i_C(z_Q)z_C=d z_D\alpha_M(xp)$ and
$l_C(b^{-1}p)=\theta_Q^{-1}(l_C(b^{-1}q))$. Splitting $d$ into Levi and radical
parts permits application of `AtOrigin`. It identifies cutting the input by
$S$ with cutting the output, translated by $i_C(z_Q)$, by the preimage of $S$
under $\theta_Q^{-1}$. The latter set is again a clopen left invariant set and
contains the identity whenever $S$ does. The scalar normalizations commute with
cutting. This gives preservation of the kernel of evaluation, so `OrbitBase.trace`
follows from `trace_of_cuts`.
