# Conjugacy invariance of $\Delta_0$ for ordinary local data

`Weil.localDeltaZeroConjugacy` proves
[`Weil.LocalDeltaZeroConjugacyStatement`](WeilLocalConjugacy.md). For a
nonarchimedean local field $F$ with separable closure $K$, fix an ordinary
local endoscopic datum and `Weil.IsQuasiSplitTransferData`. Suppose $\gamma_G$
is strongly regular and
$$
\gamma_G'=g\gamma_Gg^{-1}\quad(g\in G(F)),\qquad
\gamma_H'=h\gamma_Hh^{-1}\quad(h\in H(K)).
$$
Given admissible choices $c,c'$ for the respective pairs of rational points,
the two values of $\Delta_0$ agree. The proof first keeps $c$ while changing
$\gamma_G$, then transports $c$ along $h$, and finally compares the transported
choice with $c'$.

This is the quasi-split case of Langlands–Shelstad, *On the definition of
transfer factors* (1987), Lemma 4.1.C, pp. 29–30 of the retained PDF
`langlands-shelstad-1987-definition-transfer-factors` (SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
We compare the five factors of §3.7 directly, without dividing by a reference
value. The conjugators here are the inverses of those in the printed formulas.

## Rational conjugation in $G$

Only $\Delta_{III_1}$ in [`deltaZero`](Relative.md) takes $\gamma_G$ as
an argument. The splitting data for $\Delta_I$, the point and root data for
$\Delta_{II}$ and $\Delta_{IV}$, and the Weil data and torus point for
$\Delta_{III_2}$ stay fixed.

**Existence at the new point.** Write $\delta=c.\mathrm{image}\in T(F)$ and
let $y$ be the image of a simply connected conjugator taking $\gamma_G$
to $\delta$. We need such a conjugator for $\gamma_G'$ as well.
`change_point` adapts `IsQuasiSplitChoice.of_conj` to the separable closure.
The product morphism $G_{\rm sc}\times T\to G$ is surjective by the
derived-group product theorem and surjectivity of the central isogeny.
It is smooth by `derivedCoverTorusProductSmooth`. Its fiber over any $K$-point
is smooth and nonempty, so density of rational points over the separably
closed field $K$ supplies a point in the fiber. This avoids the
characteristic-zero assumption of §1.2, p. 5.

Applying this factorization to $(yg^{-1})^{-1}$ gives a torus element $t_1$
such that $t_1yg^{-1}$ lifts to $G_{\rm sc}(K)$. This element still takes
$\gamma_G'$ to $\delta$. For the lift $u$, the cocycle
$\sigma\mapsto u\sigma(u)^{-1}$ lies in $T_{\rm sc}(K)$ because its image
centralizes $\delta$ and `choiceCentralizerLeTorus` applies. Local constancy
follows from that of the Galois orbit map of $u$. This supplies the new
invariant class and hence the missing value witness for $\Delta_{III_1}$.

**Comparing the classes.** The proof of 4.1.C uses a kernel condition on the
lift discrepancy. `mapped_eq` only needs equality after passage to $H^1(F,T)$.
For any two projected conjugators $y,y'$ taking the respective points to
$\delta$, the element $d=y'gy^{-1}$ centralizes $\delta$ and so belongs to
$T(K)$. Rationality of $g$ gives
$$
y'\sigma(y')^{-1}=d\,y\sigma(y)^{-1}\sigma(d)^{-1}.
$$
Thus $d^{-1}$ witnesses equality of the projected cocycle classes in the
Library's coboundary convention.

**A fixed lift for the pairing.** `fixed_lift` uses the ordinary local
condition of §1.2(iv)(a). By `D.cohomologous` there is a central $z$ such
that $z^{-1}s$ commutes with the endoscopic extension. Write $z^{-1}$ as the
image of $t\in\widehat T$ under the dual torus embedding. Centrality and the
nontrivial dual root homomorphisms imply that $t$ is trivial on every coroot.
By `scRootPullback` and `splitSimplyConnectedCorootSpan`, $t s_T$ therefore
has the same restriction to $\widehat{T_{\rm sc}}$ as $s_T$. The Weyl twist in
the endoscopic $\chi$-embedding realizes the Weil action by conjugation, so
commutation of $z^{-1}s$ with the extension makes $t s_T$ Weil-fixed. The
torus action factors through a finite Galois quotient. Density of the Weil
map then gives Galois fixedness.

`rational_value` now applies functoriality of the Tate–Nakayama pairing
along $T_{\rm sc}\to T$ to both classes. Pairing their common image with
$t s_T$ gives equal values by uniqueness. Taking inverses gives equality of
$\Delta_{III_1}$ in the convention of [Invariant](Invariant.md).

## Stable conjugation in $H$

Strong regularity passes to $\gamma_G'$ by `IsStronglyRegularPoint.of_conj`.
`stable_choice` uses `endoscopicCentralizerLeTorus` at both pairs with this
ambient point. In `reembed`, `exists_torusIso_of_centralizer` descends the
isomorphism of the two endoscopic tori induced by $h$. Composing with the
second inclusion in $H$ gives an inclusion of the first abstract torus
carrying its original rational point to $\gamma_H'$. By `move_conjugator`,
the isomorphisms from the pinned torus remain valid after multiplying their
conjugators on the left by $h$.

- The ambient torus, its data, $\gamma_G'$ and $\delta$ stay fixed, so
  $\Delta_I$ and $\Delta_{III_1}$ have unchanged inputs.
- `root_sets` identifies the endoscopic roots as characters of the same
  torus. This preserves the subset of ambient roots coming from $H$ in
  $\Delta_{II}$ and the endoscopic discriminant in $\Delta_{IV}$. The
  ambient discriminant was already unchanged.
- `reindex` transports the endoscopic root pairing, base and dual root
  homomorphisms along equality of the finite indexing sets. By substitution
  it preserves the value witness and the chosen value for $\Delta_{III_2}$.

Thus `move_choice` preserves each factor for this transport. Finally
[`Weil.deltaZeroIndependence`](WeilRelativeIndependence.md), Theorem 3.7.A
and the remark on pp. 28–29, identifies the **product** at this transported
choice with the product at the arbitrary choice $c'$ for the second pair.
