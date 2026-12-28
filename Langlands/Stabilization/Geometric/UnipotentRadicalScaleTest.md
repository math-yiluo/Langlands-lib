# Detecting the radical Haar scale on one unipotent row

`UnipotentRadicalScaleTestStatement` concerns the normalization of the
induction pairing in Arthur, *A stable trace formula I. General expansions*,
§1 (1.4), (1.7), in the setting of §2, pp. 30–34. It is a consequence of
`UnipotentAdjointMeasuresStatement` and `UnipotentRadicalDetectionStatement`
with their geometric, measure and interpolation inputs.

Fix finite target and Levi unipotent series $P,Q$, integration data $D$
for the Levi induction $I$, and a Levi label $y$ in component $i$. Assume
the radical cell result and unipotent representatives on the target, and
smooth approximation and smoothness with compact support modulo the center
on the Levi test space. Write $m_y$ for the Levi quotient measure and $r_y$
for its ratio to the basis distribution indexed by $\gamma_y$. Set
$$
 V_D(f)=O_{m_y}(C_{D,i}f),\qquad
 L(f)=r_y\sum_p (I.\mathrm{ind}\Gamma(\gamma_y,p))(f).
$$
Here $C_{D,i}$ is the normalized constant term `D.value`, while $L$ uses
the prescribed induction. Write $\rho_D$ for the parabolically induced
measure and $O_d$ for the orbital values of `P.componentRatios` at the
rational unipotent labels $d$ in the target component of $y$.

The measure $\rho_D$ is nonzero. There are tests $t_d$ and nonnegative
real numbers $c_d$ such that $O_e(t_d)=\delta_{ed}$ and $V_D(t_d)=c_d$.
Each $c_d$ is nonzero exactly when the corresponding orbit in the height
domain has nonzero $\rho_D$ measure. At least one index $b$ has $c_b\ne0$.

Replace the radical Haar measures by any family $eu$, keeping the
parabolics and compact factors fixed, and call the resulting integration
$E$. With $a$ defined by $eu_i=a\,du_i$ for the original radical measure
$du_i$, the identities $\rho_E=a\rho_D$ and $V_E=aV_D$ hold. Equality
$V_E(t_b)=V_D(t_b)$ is equivalent to $eu_i=du_i$.

A `RadicalMeasure` for $y$ with underlying measure $\rho_E$ exists
exactly when both conditions below hold.

* $L(f)=0$ for every ambient test $f$ with $O_d(f)=0$ for all $d$.
* $L(t_d)=a c_d$ for every $d$.

The first condition concerns a whole subspace of tests. The second is a
finite comparison. The assertion leaves open whether the prescribed row
satisfies them for any choice of scale.
