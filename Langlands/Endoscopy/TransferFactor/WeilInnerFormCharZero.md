# Relative transfer for inner forms in characteristic zero

Let $F$ be a nonarchimedean local field of characteristic zero and $K$ a
separable closure. The three propositions in `WeilInnerFormCharZero` state
comparisons of Langlands and Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), §§3.7 and 4.1. The group denoted by $G$ in Lean is the
quasi-split group and $G'$ is the inner form. The geometric point isomorphism
$\psi:G'(K)\to G(K)$ comes from an isomorphism of groups over $K$.
[The fixed data](WeilRelativeStatements.md) use a continuous dense Weil map,
pinned dual groups and a correspondence on tori. The endoscopic extension
is an L-group of $H$.

For a matching pair $i=(\gamma_{H,i},\gamma_{G,i})$ the choices give a
representative in the quasi-split group. Put
$Q_i=\Delta_I(i)\Delta_{II}(i)\Delta_{III_2}(i)\Delta_{IV}(i)$ there.
The [relative value relation](InnerForm.md) uses the original §3.7 formula

$$
r_{ij}=\frac{Q_i}{Q_j}\left\langle\operatorname{inv}(i,j),s_{U_{ij}}\right\rangle,
\qquad U_{ij}=(T_{i,\mathrm{sc}}\times T_{j,\mathrm{sc}})/\{(z^{-1},z):z\in Z_{\mathrm{sc}}\}.
$$

The pairing in §3.4 is the relative $\Delta_{III_1}$ with this order of the
arguments. The quotient condition uses points over $K$. In characteristic
zero $K$ is algebraically closed, and the roots of unity of every positive
order are available to test divisibility of cocharacters. This field scope
avoids inferring a scheme-theoretic kernel in positive characteristic from a
condition on geometric points, which cannot detect infinitesimal subgroups.

All $G'(F)$ elements in the pairs are strongly regular. The propositions
compare witnessed values and do not assert existence of choices.

* `Weil.InnerFormRelativeFactorIndependenceCharZeroStatement` states
  Theorem 3.7.A for the relative value. Even the cochains realizing $\psi$
  may differ. The value witnesses can use different tori, embeddings,
  $a$-data, $\chi$-data and presentations of $U_{ij}$.
* `Weil.InnerFormRelativeFactorTransitivityCharZeroStatement` states Lemma
  4.1.A for three pairs and one cochain. It says $r_{12}r_{23}=r_{13}$
  without requiring that the choices at a shared pair agree.
* `Weil.InnerFormRelativeFactorConjugacyCharZeroStatement` states Lemma
  4.1.C for a fixed reference pair and cochain. The first endoscopic point
  may be replaced by an $H(K)$-conjugate in $H(F)$, and the first point of
  the inner form by a $G'(F)$-conjugate. The new point of the inner form
  is strongly regular by conjugacy.

The first two comparisons allow general matrix data with the stated Weil
hypotheses. For the last, `StandardEndoscopicDatum` imposes the ordinary
local condition of §1.2(iii)–(iv)(a), p. 5. The central cocycle is a
coboundary, so a central adjustment of $s$ gives a fixed lift without
changing the restriction to the dual of $T_{\mathrm{sc}}$. This is a
condition on the dual datum. The statement places no lifting condition
on a rational conjugator. In particular, one cannot in general assume
that the discrepancy of a geometric lift lies in the kernel of
$G_{\mathrm{sc}}\to G$, as in the proof on pp. 29–30. A lift of the
adjoint action has central discrepancy, and the center of
$G_{\mathrm{sc}}$ can be larger than this kernel. The module states
these comparisons only.
