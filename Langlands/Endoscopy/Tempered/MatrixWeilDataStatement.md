# Weil data from matrix pairings under a dimension bound

`Langlands.Endoscopy.Tempered.MatrixWeilDataStatement` gives a sufficient
dimension condition for constructing the auxiliary Weil data in the direct
calculation of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5 (pp. 189–195). The dimension bound belongs to this linear
algebra construction. It is not a hypothesis of Theorem D.2.1.

Fix a `PadicField` with its topological data, an additive character $\psi$
and a self-dual Haar measure $\mu$. Suppose that $\beta,\beta_1,\beta_2$
are classical matrix trace pairings on finite-dimensional spaces with the
module topologies. Their lists $C,C_1,C_2$ must satisfy
`CartanLines.Endoscopic`. Write $r$ for the sum of the trivial, quadratic
and middle counts in $C$. Assume that the source space of $\beta$ has
dimension at least $3r$ and that $\beta'$ is linearly isometric to the
sum of $\beta_1$ and $\beta_2$.

Write $E$ for `CartanLines.tateProduct` with the fixed character and measure.
Let $\Delta_{\rm spl}\ne0$ and assume
$$
\Delta_w=\frac{E(C)}{E(C_1)E(C_2)}\Delta_{\rm spl}.
$$
Then there are `WeilData` satisfying both numerical `Kottwitz` identities,
with Whittaker factor $\Delta_w$, splitting and opposite factors both
$\Delta_{\rm spl}$, and minimal torus epsilon values $E(C)$ and
$E(C_1)E(C_2)$ at $\psi$. The common torus epsilon function agrees with
the endoscopic one, both quadratic forms on the complements are unchanged
under rescaling, and the endoscopic complement has two complementary
isotropic subspaces.

These are auxiliary trace-form identities. The construction requires no
specified toral embedding and makes no claim of realizing group-theoretic
torus transfer or the canonical bracket forms in D.3.
