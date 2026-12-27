# Conjugacy invariance of $\Delta_0$ for ordinary local data

`Langlands.Endoscopy.TransferFactor.Weil.LocalDeltaZeroConjugacyStatement` states
the quasi-split case of Langlands–Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), Lemma 4.1.C, pp. 29–30. It uses the normalization $\Delta_0$
of §3.7, p. 28.

Let $F$ be a nonarchimedean local field with separable closure $K$. Use the fixed
data `Weil.IsQuasiSplitTransferData` of [WeilRelativeStatements](WeilRelativeStatements.md),
including the continuous dense map $W\to\operatorname{Gal}(K/F)$, the pinned dual
groups and the torus correspondence. Take `D : StandardEndoscopicDatum L`.
For strongly regular $\gamma_G\in G(F)$ suppose that
$$
\gamma_H'=h\gamma_Hh^{-1}\quad(h\in H(K)),\qquad
\gamma_G'=g\gamma_Gg^{-1}\quad(g\in G(F)),
$$
with $\gamma_H,\gamma_H'\in H(F)$. For any two admissible choices for the
respective pairs, `deltaZero` has the same value. This comparison presupposes
that the choices exist and uses the case in which the endoscopic extension is
an L-group of $H$. The module states the comparison without proving it.

## Why the local condition matters

The more general `Weil.DeltaZeroConjugacyStatement` allows an arbitrary ambient
twist and central class. The ordinary local assertion here uses §1.2(iii)–(iv)(a),
p. 5. In [Data.Basic](../Data/Basic.md), `StandardEndoscopicDatum` takes the
untwisted L-group and the trivial central class. By `D.cohomologous` the cocycle
of conjugation by $s$ has the form $w\mapsto z\,w(z)^{-1}$ with
$z\in Z(\widehat G)$. Hence $z^{-1}s$ centralizes the image of the endoscopic
extension. This gives a fixed lift in the dual of the matching torus $T$ with
the same restriction to the dual of $T_{\rm sc}$.

In the proof of 4.1.C a lift over $K$ of the rational conjugation can contribute
a cocycle in $\ker(G_{\rm sc}\to G)$ to the invariant in §3.4. Its class in
$H^1(F,T_{\rm sc})$ maps to zero in $H^1(F,T)$. Functoriality of the torus pairing
against the fixed lift then gives a factor of $1$. Fixedness of the restriction
alone would leave this step unjustified. The statement allows every $g\in G(F)$,
including those whose action has no lift in $G_{\rm sc}(F)$.
