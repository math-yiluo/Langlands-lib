# Pullback of continuous Whittaker functionals

`Langlands.Archimedean.whittakerAutomorphism` proves
[`WhittakerAutomorphismStatement`](WhittakerAutomorphismStatement.md).
Let $G$ be a real Lie group with model with corners $I$, and let $\pi$ be
an action by bounded complex-linear operators on a complex normed space $E$.
Suppose $\theta$ is a smooth automorphism with smooth inverse and the continuous
complex-linear equivalence $U$ satisfies $U\pi(g)=\pi(\theta(g))U$.
The proof works with the four independent universes of the statement.
It requires neither completeness of $E$ nor joint continuity of the action.

## Restriction and derivatives

Write $f_v(g)=\pi(g)v$. Applying the intertwining equation at $\theta^{-1}(g)$
gives the orbit identity
$$
f_{Uv}=U\circ f_v\circ\theta^{-1}.
$$
With scalars restricted to $\mathbb R$, the bounded operator $U$ is smooth.
Thus $Uv$ is smooth whenever $v$ is. Applying $U$ to both sides verifies
$U^{-1}\pi(g)=\pi(\theta^{-1}(g))U^{-1}$. The same argument for $U^{-1}$
uses smoothness of $\theta$ and gives surjectivity on smooth vectors.
`LinearEquiv.ofSubmodules` now restricts $U$ to the complex-linear equivalence
$T$ of smooth vectors.

Let $D=d(\theta^{-1})_1$, written in the model space. The proof applies
`mfderiv_comp` twice to the orbit identity at $1$. Since $\theta^{-1}(1)=1$
and the real derivative of $U$ equals $U$, evaluation on a direction $X$ gives
$$
d\pi(X)(Uv)=U\bigl(d\pi(DX)v\bigr).
$$
For a word $W=[X_1,\ldots,X_k]$, write $d\pi(W)=d\pi(X_1)\cdots d\pi(X_k)$
and $DW=[DX_1,\ldots,DX_k]$. Induction gives
$$
d\pi(W)Tv=U\bigl(d\pi(DW)v\bigr).
$$
The empty word acts as the identity. For a head and tail, the induction
hypothesis moves $U$ past the tail. `smoothIteratedLieDerivative_apply`
identifies the transformed tail derivative with the underlying vector of
`smoothIteratedLieDerivative`, so it is smooth and the one-letter formula
applies to the head.

## Continuity and covariance

The topology on [`DerivativeSmoothVectors`](SmoothDerivativeTopology.md) is
induced by the map into the product of copies of $E$ indexed by words.
Write $e$ for `DerivativeSmoothVectors.toSmooth`. By the word identity, the
$W$ coordinate of $e^{-1}Te$ is `derivativeCLM` at $DW$ followed by $U$.
Each such composite is continuous, so `continuous_pi` and
`continuous_induced_rng` give continuity of $e^{-1}Te$.
For a Whittaker functional $\ell$ on smooth vectors,
`continuous_of_isContinuousOnSmoothVectors` makes $\ell\circ e$ continuous.
Composing with $e^{-1}Te$ and using `isContinuousOnSmoothVectors_of_continuous`
gives the required finite derivative seminorm bound for $\ell\circ T$.

For each $n\in N$, choose the supplied $n'\in N'$ with $n'=\theta(n)$
and $\chi'(n')=\chi(n)$. The intertwining identity on underlying vectors
gives $T\pi(n)v=\pi(n')Tv$ in the smooth subspace. Thus
$$
(\ell\circ T)(\pi(n)v)=\ell(\pi(n')Tv)=\chi'(n')\ell(Tv)
  =\chi(n)(\ell\circ T)(v).
$$
This proves covariance even when $\theta(N)$ is a proper subgroup of $N'$.

## Relation to Whittaker normalization

For a preserved datum, the argument gives an action by pullback on the
space of continuous Whittaker functionals. Kaletha–Mezo, §4.6, pp. 28–29,
use the isomorphism $\pi\circ a^{-1}\to\pi$ fixing the Whittaker line in
the construction immediately before Theorem 4.6.3
(`kaletha-mezo-2605-06922-v1-pdf`, arXiv:2605.06922v1).
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, p. 195,
use a Whittaker datum with a stable representative for the pinned outer
action (`agikms-2410-13504-v3-pdf`, arXiv:2410.13504v3).
The proof here derives the smooth-vector comparison from the orbit identity,
extending the conjugation calculation in [SmoothAction](SmoothAction.md).
Existence of the intertwiner and multiplicity one are separate questions.
