# The shifted lift and restriction of the signed operator

`SignedRestrictionTraceStatement` is a derived source calculation for [AGIKMS](https://arxiv.org/abs/2410.13504v3), Theorem 1.8.1(1) on p. 27, §1.10 on pp. 29–30, Lemma 6.3.1 on pp. 106–107 and Appendix D.2 on pp. 181–182. It concerns a proper signed presentation with a positive-degree even orthogonal residual group. The full group of points is denoted by $G$ and its identity component by $H$.

## Which representative enters the equation

Write $x$ for the representative attached to the Weyl part of the word and $s_0$ for the residual label. `SignedSource` supplies the residual shift $\epsilon$, equal to the identity for a plus label and to the chosen outside involution otherwise. Let $m$ be the image of $(1,\epsilon)$ under the Levi section. The representative `corrected` is $mx$. The proposition `Correction` identifies this element with $xm$ and identifies the representative condition in every generic realization with equality to `corrected`. The order on the right is useful for the residual adjustment in `PacketStage` when the same residual image is used there.

For any ambient determinant character taking the value $1$ on $H$ and $-1$ outside, assume that its value on the parabolic is the sign of the residual projection, as in `EvenParabolicSignStatement`. Then

$$mx\in H\quad\Longleftrightarrow\quad (x\in H\ \Longleftrightarrow\ s_0\in A_0^+).$$

In particular an outside bare representative and an outside residual shift yield a connected product. The criterion concerns the two signs on the same presentation. It does not infer the sign of the bare representative from a dual component label.

## Connected tests

Assume `ConnectedLines` and `CommonCell` for a Whittaker subgroup contained in $H$. The latter includes full open-cell heredity, smoothness, finite residual Whittaker dimension and ordinary equations on the shifted lifts for generic classes. `ArthurActionStatement` supplies `CommonCell` from the corresponding Arthur charts and geometric hypotheses. The conclusion gives index two, total full Whittaker dimension two over residual occurrences and invariance of every full Whittaker functional under the original paired operator.

For every supplied splitting of the restricted inductions satisfying the stated multiplicity bound, the conclusion `ConnectedTrace` includes scalar one on each generic summand and counts generic occurrences with repetitions. A single test on $H$ has character value one on those occurrences and zero on the others. Its zero extension gives the value one for the actual normalized `Operators.value` on the word. The trace conclusion uses no membership condition on $x$ or $mx$. This is a source calculation. It does not give a selection of connected inducing classes, the exceptional Whittaker equation or an endoscopic comparison.
