# The ordinary splitting cocycle in Kostant coordinates

Kottwitz, *Transfer factors for Lie algebras* (1999), Lemma 4.3 and the proof of
Theorem 5.1, computes the normalizer cocycle of an element in the affine space
$\mathfrak b_0+X_-$. This file gives a rank one proof of the product calculation
under explicit coordinate hypotheses. It uses the negative simple root vectors
in $X_-$, so the diagonal factor involves the root value itself. Kottwitz's
Lemma 4.2 for the opposite affine space has the inverse value.

## Inputs for the calculation

The ambient group $G$ acts on $L$, intended to be the Lie algebra with the adjoint
action. The torus chart $\iota$ uses `EllipticSplitting.Point X`. Write $T$ for
its image and $U,V$ for the positive and negative unipotent groups. `Normalized`
means membership in $UV$ with torus coordinate one. `Rational` assumes
$U\cap\langle V,T\rangle=V\cap T=1$, conjugations $S,\tau$ compatible with the action,
stability of $U,V$, reality of $Z$, and $\tau H_0=H_n$. Stabilizers of the two
endpoints lie in $T$ by the regularity input.

For the successive simple reflections in a word of length $n$, `Coordinates` uses
homomorphisms $\phi_i$ from $\mathrm{SL}_2(\mathbf C)$. Put
\[
 n(z)=\begin{pmatrix}0&z\\-1/z&0\end{pmatrix},\qquad
 N_j=\prod_{i<j}\phi_i(n(1))
\]
in increasing order. The diagonal of the $i$th copy fixes $H_i$ and
$\phi_i(n(1))$ takes $H_{i+1}$ to $H_i$. The negative radical admits a factorization
$v=\phi_i(x_-(t))r$ with $r$ in the remaining radical. Conjugating $r$ by
$\phi_i(n(z))^{-1}$ keeps it in $V$. The negative simple coefficient of
$v\cdot H_i$ is $t a_i$, with $a_i$ the simple root value at $H_i$. The corresponding
coefficient of every $u\cdot Z$, $u\in U$, is $c_i^{-1}$, where the positive pinning
has been multiplied by $c_i$. `Coroots` says that $N_i$ transports the diagonal of
$\phi_i$ to the cocharacter with pairing $l_i$. For a reduced word the resulting
list is indexed by the inversion set. These hypotheses allow repeated simple
reflections and require no choice of order outside the given word.

## Verified product calculation

Suppose $g=uv$ takes $H_i$ to $Z$. Comparing coefficients of $v\cdot H_i$ and
$u^{-1}\cdot Z$ gives $t=1/z$ for $z=c_i a_i$. `rank_one` checks
\[
 x_-(1/z)n(z)=x_+(z)x_-(-1/z)
\]
by matrix multiplication. `Coordinates.step` moves the remaining radical through
$\phi_i(n(z))$ and uses this identity to keep $g\phi_i(n(z))$ in $UV$ as it takes
$H_{i+1}$ to $Z$. `Coordinates.walk` iterates. `Coroots.product` moves all diagonal
terms to the left. Starting at $H_0$, the resulting product on the right of $g$
gives another normalized diagonalizer of $H_n$, as does $S(g)$. The opposite
group intersections imply `Normalized.unique` for two such elements differing
on the right by an element of $T$. Thus `cocycle` proves
\[
  g^{-1}S(g)=\iota(\mathrm{correction}(l,c a)) N_n .
\]
The occurrence of $c a$ also accounts for the change of pinning in Kaletha,
[arXiv:1204.0132v2](https://arxiv.org/abs/1204.0132v2), Lemma 4.2, pp. 10–11.

## Change of diagonalizer and twisted application

`RealEllipticKostantStatement` assumes such a normalized $g$ exists and allows any
$h$ taking $H_0$ to $k\cdot Z$ with $S(k)=k$. Conjugation on the transported
torus is required to be elliptic. The statement asks for a single $d$ in the
complex torus such that for every list $b$ of nonzero values,
\[
 \iota(\mathrm{correction}(l,b))N_n S(h)^{-1}h
   =\iota\big(\mathrm{correction}(l,b/(c a))\,\delta d\big).
\]
The expected $d$ measures the difference between $h$ and $kg$ in the torus.
The file states this change formula. Assuming it, `ordinary` specializes to $b=c a$.
`twisted` applies `EllipticSplitting.splitting` for positive $c_i$ and $a_i/b_i$,
with the chart and twist hypotheses made there, to get triviality in the fixed
point group for the original $b$.

This reduction serves Adams–Kaletha, [arXiv:2409.13375v1](https://arxiv.org/abs/2409.13375v1),
Lemma 5.5.1, and Kaletha–Mezo, [arXiv:2605.06922v1](https://arxiv.org/abs/2605.06922v1),
Lemma 6.10.5. Constructing the normalized diagonalizer, verifying the coordinates
for the simply connected group and identifying the real orbit of the generic
parameter are separate geometric inputs.
