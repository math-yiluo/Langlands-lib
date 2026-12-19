# The outer involution on the two generic occurrences

The theorem `Langlands.Endoscopy.Tempered.outerPairing` proves
[`OuterPairingStatement`](OuterPairingStatement.md) in all eight of its
universes. It uses only the detection predicate `DetectsOuterGeneric`, ECR2
for the fixed endoscopic data at the given representative $s$, the paired
packet condition `B.Paired`, the index of the even orthogonal group and the
vanishing of the Arthur element. The hypotheses that the parameter is
tempered, that $s$ lies outside the determinant kernel and that $\epsilon$
lies outside the identity component are not used by the argument.

## The weighted sum of ECR2

Write $\pi_j$ for `packetRep B x j`, $\Theta_j$ for the character of the
class at the occurrence $j$, and $\langle s,\pi_j\rangle$ for
`B.sign x j s`. The detection hypothesis supplies coefficients $c_k$, full
tests $f_k$ with the support required by ECR2 and matching endoscopic tests
$h_k$ with

$$\sum_k c_k\,\mathrm{value}(h_k)=1 .$$

Put $t_j=\sum_k c_k\,\Theta_j(f_k)$, the scalar of the detection predicate.
ECR2 identifies each $\mathrm{value}(h_k)$ with the packet distribution of
`ECR.Spectrum.distribution` at $s$. The group is even orthogonal, so the
index `ECR.Kind.index` is $2$; the Arthur element is $0$, so the pairing is
evaluated at the class of $s$ itself, which is $\langle s,\pi_j\rangle$.
Hence

$$\mathrm{value}(h_k)=\tfrac12\sum_j\langle s,\pi_j\rangle\,\Theta_j(f_k),$$

and exchanging the two finite sums gives

$$\sum_j \langle s,\pi_j\rangle\,t_j = 2 .$$

## Reduction to the two generic occurrences

Let $a\neq b$ be the two occurrences with nonzero Whittaker spaces. At any
other occurrence the space `functionals U χ (packetRep B x j)` is not
nontrivial, hence a subsingleton, and the detection predicate gives $t_j=0$.
`Fintype.sum_eq_add` then reduces the identity to

$$\langle s,\pi_a\rangle t_a+\langle s,\pi_b\rangle t_b=2 .$$

## The detected scalars are signs

Let $j\in\{a,b\}$ and choose a nonzero Whittaker functional $\ell$ at $j$.
The detection predicate gives $\ell\circ\pi_j(\epsilon)=t_j\,\ell$. Since
$\epsilon^2=1$, the endomorphism $T=\pi_j(\epsilon)$ satisfies $T\circ T=1$, so

$$\ell=\ell\circ T\circ T=t_j\,(\ell\circ T)=t_j^2\,\ell ,$$

and $t_j^2=1$ because $\ell\neq0$ (the private lemma `mul_self_of_comp`).
Thus $t_j=\pm1$. The second clause of `B.Paired` gives
$\langle s,\pi_j\rangle=\pm1$, so each product
$\langle s,\pi_j\rangle t_j$ is $\pm1$. Two numbers in $\{1,-1\}$ with sum
$2$ are both $1$:

$$\langle s,\pi_a\rangle t_a=\langle s,\pi_b\rangle t_b=1 .$$

## The conclusion at every occurrence

For an occurrence $j$ and a Whittaker functional $\ell$ at $j$,

$$\ell\circ\big(\langle s,\pi_j\rangle\pi_j(\epsilon)\big)
  =\langle s,\pi_j\rangle\,(\ell\circ\pi_j(\epsilon))
  =\big(\langle s,\pi_j\rangle t_j\big)\,\ell .$$

If $j$ is $a$ or $b$ the scalar is $1$ by the previous step. Otherwise the
Whittaker space at $j$ is a subsingleton, so $\ell=0$ and both sides vanish.

## Source

The statement and its setting follow Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, as described in
[`OuterPairingStatement`](OuterPairingStatement.md). The argument above is
the internal reduction described there; it uses no further input from the
source.
