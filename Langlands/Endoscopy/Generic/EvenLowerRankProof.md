# Commutator rank in the rational even orthogonal model

The theorem `Langlands.Endoscopy.Generic.evenLowerRank` proves
`EvenLowerRankStatement` by specializing `skewDrop` to the Gram matrix of
`EvenOrthogonal.form m d`, the form $H^m\perp\langle 2,-2d\rangle$ on
$F^{2m+2}$. Three public lemmas record the facts about this model that the
specialization needs.

## The Gram matrix

Write $b$ for `EvenOrthogonal.gram m d`. The lemma `EvenLowerRank.gram_symm`
proves $b^t=b$ from the swap identity `conj_swap` of the form, applied to
standard basis vectors. In characteristic zero, `EvenLowerRank.gram_unit`
proves that $b$ is invertible: by `EvenOrthogonal.signed_det_gram`,
$(-1)^{m+1}\det b=4d$, which is nonzero.

## The dimension of the Lie algebra

The lemma `EvenLowerRank.dimension` proves
$\dim V=(m+1)(2m+1)$ for $V=$ `EvenOrthogonal.lieSpace m d` in
characteristic zero. For $X\in V$ the matrix $bX$ is skew-symmetric. Its
strict upper triangle determines $X$: its diagonal vanishes because $2\ne 0$,
its lower triangle is the negative transpose of the upper one, and $b$ is
invertible (the private lemma `zero_of_upper`). Fix an ordering of the
$2m+2$ indices. The private linear map `pack` stores the strict upper
triangle of $bX$ in the strict upper part of a square matrix, the strict
upper triangle of $bY$ transposed in its strict lower part, and a vector
$z\in F^{2m+2}$ on its diagonal. This map $V\times V\times F^{2m+2}\to
M_{2m+2}(F)$ is injective, so

$$
2\dim V+(2m+2)\le (2m+2)^2,
$$

that is, $\dim V\le (m+1)(2m+1)$. The lower bound
$(m+1)(2m+1)\le\dim V$ is the third component of
`Tempered.lieDimension`.

## The rank bound

Let $x\in V$ with $x^{2m}=0$. Since $2m+1<2m+2$, `skewDrop` applies with
exponent $2m$ and gives $2m+2<2c$, where $c$ is the kernel dimension of the
commutator $y\mapsto xy-yx$ on $V$; thus $c\ge m+2$. Rank-nullity and the
dimension formula give the rank
$(m+1)(2m+1)-c\le 2m^2+2m-1<2m(m+1)$.
