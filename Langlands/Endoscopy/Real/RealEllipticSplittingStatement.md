# A twisted splitting class for an elliptic real torus

## Sign coordinates

Write the character group $X$ multiplicatively, and model the complex points by
$T=\operatorname{Hom}(X,\mathbf C^\times)$. Real conjugation in the elliptic case is
$\sigma(t)(x)=\overline{t(x)}^{-1}$. The automorphism $\theta$ of $X$ acts by precomposition.
`EllipticSplitting.fixed` uses all fixed points, with no connectedness assumption.
`cycles` consists of fixed $t$ satisfying $t\sigma(t)=1$. Dividing this group by the image
of $b\mapsto\delta b=b/\sigma(b)$ on the fixed points defines `H1`.

`RealEllipticSplittingStatement` states that the map
\[
 \operatorname{Hom}(X,\{\pm1\})^\theta\longrightarrow H^1(\mathbf R,T^\theta)
\]
induced by including the signs as cocycles is bijective. It allows any commutative group
$X$ and any automorphism. This is a derived description of the cohomology in the splitting
computation. Indeed the cocycle condition makes every value real, while a coboundary
has positive values. Positive characters admit multiplicative positive square roots.
The file constructs the map `signCycle` and states its bijectivity after passage to classes.

## Descent and change of a-data

`descend` proves that an ordinary coboundary which is a fixed cocycle has a fixed
trivialization. Replace $b(x)$ by $|b(x)|$. This preserves $\delta b(x)=|b(x)|^2$ and
makes the trivialization invariant because the square of its positive value is invariant.
`class_eq` applies this to the quotient of two cocycles.

For a finite inversion set $R$, let $l_i$ be the pairings with the coroots. The correction
`correction l a` evaluated at $x$ is $\prod_{i\in R} a_i^{l_i(x)}$.
`correction_fixed` uses a permutation of the indices compatible with $\theta$ and
preserving $a$. If $b_i=r_i a_i$ with $r_i>0$, `rescale` expresses the change as
$\delta c$, where $c$ is the correction formed with $\sqrt{r_i}$.

The formula in Kottwitz–Shelstad, [arXiv:1201.5658v1](https://arxiv.org/abs/1201.5658v1),
(2.1.2)–(2.1.4), gives `transported` after conjugating back by $h^{-1}$. Its value is
$\iota(\mathrm{correction}(l,a))n S(h)^{-1}h$, where $S$ is ambient conjugation.
As in Lemma 2.2.2 and Proposition 2.2.3, an ambient automorphism $A$ induces the
twist in the injective chart $\iota$, fixes $h,n$, and commutes with $S$.
Under these hypotheses `splitting` deduces the following implication. If the expression
for $b$ equals $\iota(\delta d)$ for some ordinary torus point $d$, the expression for
$a$ is the image of a fixed cocycle of class one. The proof cancels the correction for
the rescaling to obtain $\delta(c^{-1}d)$, checks invariance and applies `descend`.
`factor_one` then gives value one under every character of `H1`.

The application is to factor $\Delta_I$ in Kaletha–Mezo,
[arXiv:2605.06922v1](https://arxiv.org/abs/2605.06922v1), Lemma 6.10.5, in the real
character comparison of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix E.1. Adams–Kaletha, [arXiv:2409.13375v1](https://arxiv.org/abs/2409.13375v1),
Lemma 5.5.1, pp. 59–60, treats ordinary triviality using a Kostant section and a change
of pinning. The chart, pinning data and initial ordinary trivialization are inputs here.
This file does not construct them or identify the specific character of the transfer factor.
