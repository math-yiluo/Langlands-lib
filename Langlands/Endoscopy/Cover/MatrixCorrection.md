# The pinned action and the factor of the matrix section

`MatrixCorrectionStatement` gives the group calculation in Kaletha,
*Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
Lemma 3.1.2 and (3.1.2)–(3.1.4), pp. 46–47. It uses a full subgroup
`B.group` in a matrix realization. The matrices $m(w)$ witness fullness.
The subgroup at $1$ is `B.dual`. For a standard endoscopic datum $D$,
one can take `B` to be `D.matrixLGroup`, so these are exactly `D.group`
and `D.dual`.

Let $p=(z,c)$ be an `IsEndoscopicLabel` for $m$ and the simple root
parametrizations $U_i$. The hypotheses prescribe the action of $m$ on
the dual torus $j$, the torus weights of the $U_i$, and centrality in
the dual group of torus elements annihilating the image of $f$. In the
root datum application that image is the simple coroot span. Local
constancy of $m$ and existence of a locally constant lift of $c$ are
explicit inputs.

`matrixRow` gives the extension, with an embedded kernel and continuous
projection. For every locally constant lift $l$ of $c$, `matrixSection`
has matrix coordinate $j(l(w))^{-1}m(w)$. It is continuous, preserves
the simple root parametrizations with permutation $\pi$, and has factor

$$
j\left(z(w,v)l(wv)\big(l(w)\,{}^w l(v)\big)^{-1}\right).
$$

Conjugation by these sections gives one jointly continuous action on the
whole dual group with the prescribed action on its torus. Uniqueness is
among actions induced by all these sections. The assertion allows
unnormalized lifts. Normalized lifts give the factors used in (2.6.2).
