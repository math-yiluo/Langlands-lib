# The real parabolic modulus on the cocharacter filtration

`RealRaoParabolicStatement` supplies the modulus and filtration action
in the real slice calculation motivated by the parabolic and the
R. Rao formula in Arthur, *The local behaviour of weighted orbital
integrals*, pp. 246–247. It is the real counterpart of
`Unramified.RaoParabolicStatement`.

Let $G$ be a smooth affine real group with cocharacter $\chi$, with the
affine model of its dynamic parabolic. Write $W_n$ for the sum of
the adjoint weight spaces of weights at least $n$. The differential
of the parabolic inclusion has image $W_0$. The real points $Q$ of
the parabolic form a closed subgroup of $G(\mathbb R)$ and
$\operatorname{Ad}(q^{-1})W_n=W_n$ for every $q\in Q$ and $n\in\mathbb Z$.

Writing $R$ for the automorphism induced by $\operatorname{Ad}(q^{-1})$
on $W_0$, the modular character satisfies
$$
\Delta_Q(q)=|\det_{\mathbb R}R|^{-1}.
$$
Here right translation by $q$ pushes forward left Haar measure to
$\Delta_Q(q)$ times that measure. The inverse occurs because the
slice coordinates use right conjugation.
