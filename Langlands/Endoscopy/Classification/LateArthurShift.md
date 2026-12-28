# Localization and the Arthur shift

`LateArthurShiftStatement` isolates the change of variables used in Arthur,
*The Endoscopic Classification of Representations*, §7.4, pp. 419–420,
(7.4.8)–(7.4.11) and the paragraph invoking Lemma 4.4.1, and Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, §8.4, p. 239, (8.4.3)–(8.4.5).

For a globalization `Γ` let $X$ be `Late.components Γ.blocks x.G.kind`.
The central $-1$ of the Arthur $\mathrm{SL}_2$ acts by $(-1)^{n_i-1}$
on the block with Arthur dimension $n_i$. Thus `Late.arthurVector` has
coordinate one in $\mathbf F_2$ exactly on the blocks of even Arthur
dimension. Each such block has even total degree, so every summand of the
determinant vanishes. `Late.arthurVector_det` proves this before passage to
the central quotient. Consequently the class `Late.arthur` belongs to $X$
even when the component group uses the image of the determinant kernel.

Write $s$ for this class. The statement says that the full localization of
$s$ agrees with the class of the local `sArthur` at the distinguished place
and at each auxiliary place of `Γ`. Further, for any additive character
$\epsilon$ with values in $\mathbf C$ and any $T:X\to\mathbf C$,
$$
\sum_{t\in X}\epsilon(s+t)T(t)
=\sum_{y\in X}\epsilon(y)T(s+y).
$$
Thus the term at $y=0$ after translation is the one indexed by $s$ before
translation. The identification of the endoscopic sign with
$\epsilon(s+t)$ and the evaluation of the transferred distribution $T$
are separate inputs to this calculation.
