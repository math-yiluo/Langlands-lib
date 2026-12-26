# Proof of regularity for the twisted comparison

`twistedCorrectionRegularity` proves `TwistedCorrectionRegularity`. The
comparison comes from Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.9, pp. 209–211, proof of (4). The proof
uses the germ identities `rationalCharacterLaws` of
`RationalCharacterProof`.

## Rewriting the products

For each parabolic $S$ let $w_b(\beta)$ be the logarithm of the base
$b(\beta|_a)$ if the restriction $\beta|_a$ is positive for $S$, and zero
otherwise. The value of `centralizerProduct` at $\Lambda$ is
$\exp\bigl(i\,\Lambda(V)/2\bigr)$, where
$$V(T,\rho,b,S)=\sum_{\beta\in T}w_b(\beta)\rho(\beta)|_a.$$
The proof partitions the sum by restriction, observes that positivity is
constant on each fibre and expands the exponential of the sum. In particular
all products are nonzero, which gives the factorization $r=c\,r_0$.
Smoothness of the products and their quotients follows by composition with
the complex exponential. For the wall identities let $\Lambda$ vanish on the
wall normal $v$. A root whose restriction is annihilated by $\Lambda$
contributes zero to the exponent, because by the root-line hypothesis
$\rho(\beta)|_a$ is a multiple of $\beta|_a$. For every other root, the
ambient root witnessing positivity has restriction off the line of $v$,
since its multiple $\beta|_a$ is not killed by $\Lambda$. The adjacency
condition therefore places it in both parabolics, so positivity, and with
it the weight, is the same for the two.

## General position

For each nonzero restricted root the corresponding rational character
is nonzero. Its pairing is a nonzero linear form over $F$, as one sees
on a coordinate vector. The finite family of such forms has a common
nonvanishing point $v$ by `Module.Dual.exists_forall_ne_zero_of_forall_exists`.
In each coordinate lift $v_i z$ by adding one to its image under
`scalarExpChart`, using the unit $1$ where this value vanishes.
This gives a map tending to one whose logarithms are eventually $v_i z$.
By `rationalCharacterLaws` the root base is then the absolute value of
twice the corresponding pairing. For $z$ sufficiently small and nonzero
all these bases are nonzero. Thus the general-position filter is nontrivial.

## Cancellation

Put $d(m)=\sum_i|m_i|$ on rational coordinates and write
$b_1(\alpha)=|d(\chi(\alpha))|_F$. For $q\in\mathbb Q_{>0}$ both
$d(qm)=qd(m)$ and the local base identity for $qm$ multiply the respective
absolute values by $|q|_F$. Hence off the walls the difference of logarithms
is unchanged. For each pair of roots on one positive rational ray, fix a
single positive multiplier $p$. For zero restriction both weights vanish.
Otherwise the two restrictions are nonzero restricted roots, so the scaling
hypothesis gives $\chi(p\alpha)=p\chi(\alpha)$, and positivity is the same
on this ray for every $S$. Taking the intersection over the finitely many
pairs thus makes $w_b-w_{b_1}$ constant on each ray, eventually in the
general-position filter and simultaneously for all $S$.

`weighted_sum` groups both sums using the ray subsets of $T\cup U$ as
indices. Each difference of weights can be taken outside its ray sum.
The hypothesis on the coefficients now gives
$$V(T,\rho,b,S)-V(T,\rho,b_1,S)=V(U,\tau,b,S)-V(U,\tau,b_1,S).$$
Evaluating and exponentiating proves equality of the two comparison
families as functions of both variables.
