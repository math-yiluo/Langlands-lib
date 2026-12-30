# The first factor from a rational Kostant lift modulo the center

`Langlands.Endoscopy.Tempered.KostantCoverFactorStatement` gives a sufficient
condition for the first factor in an ordinary Lie diagram to be one. It
specializes the Kostant section calculation of Kottwitz, *Transfer factors
for Lie algebras*, §§5.5–5.9, pp. 136–137, to the simply connected cover
used by the splitting term in AGIKMS, Appendix D, Lemma D.3.1, pp. 185–188.
The formulation modulo the center accounts for the reductive target and
the use of the full centralizer in the ordinary diagram.

Let $F$ be a nonarchimedean local field of characteristic zero and $K$ a
separable closure. Take an ordinary context with affine groups $G,S,H$
locally of finite type, $S$ connected reductive, a diagram $D$ and a
factor choice $b$. Write $f:S_{\mathrm{sc}}\to S$ for the composite of
the simply connected cover with the inclusion of the derived group.
In the splitting on this cover, replace each simple root vector $X_j$
by $c_jX_j$, where $c_j$ is the integral coefficient of the corresponding
simple coroot in the sum of positive coroots. Assume a pinning with these
vectors is given. This auxiliary pinning specifies the Kostant slice.
The factor $b.I$ uses the original splitting on the cover.

Suppose $z$ is a regular Cartan point for the auxiliary pinning and
$Y\in\mathfrak s_{\mathrm{sc}}(F)$ extends to a point on that slice with
the same characteristic as $z$. Assume the entire group scheme $S$
centralizes $D.z-df(Y)$. Then $b.I=1$. The assertion does not assume a
transporter or an identification of covering tori. Existence of a suitable
$Y$ is a hypothesis.
