# Stable invariants for a Levi datum in two steps

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.2 p. 59, express invariance under automorphisms of the pair
as invariance under the datum automorphisms followed by invariance
under a Weyl subgroup (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
`LocalFamily.Transitions.fixed_lower_iff` proves the corresponding formula
for a lower label of the [diagram of transitions](TransitionCompatibility.md).
It uses the given transition representatives and the descent laws.
Identification with particular groups of automorphisms of endoscopic
data depends on the choice of representatives.

Write $R$ for the representative group, $V$ for the stable orbital
quotient, and $f:R\to W(M)$ for the [Weyl projection](TransitionWeyl.md).
Set $K=\ker f$ and $W'=\operatorname{im} f$. There are two distinct
kinds of innerness.

* Membership in $K$ means that the source action is rationally inner.
  The target action may still be nontrivial. `kernelFixed` takes its
  invariants $V^K$.
* A normal subgroup $N$ of [inner changes](TransitionQuotient.md)
  satisfies conditions on both sides. It lies in $K$ and acts trivially
  on $V$. `quotientWeyl` descends $f$ to $R/N$ with the same image.
  `kernelFixed_iff_quotient` shows that taking invariants under the kernel
  of this descended map with the descended stable action again gives
  $V^K$. Both verifications use surjectivity of the quotient map.

The representation `onKernelFixed` transports Mathlib's
`Representation.quotientToInvariants` across $R/K\simeq W'$.
`onKernelFixed_apply` computes the action of $f(g)$ on $V^K$ by applying
$g$ on $V$. Surjectivity onto $W'$ and the image description of the
stable symmetry group now give

$$
V^R = (V^K)^{W'}
$$

under the natural inclusion. At a lower label the left side is exactly
`Diagram.fixed` for the diagram constructed from the transitions.

`projectLower` applies Mathlib's finite group average on $V^K$ and takes
its values in this actual lower fixed subspace. It uses finiteness of the
[rational twisted Weyl group](WeylAction.md) and characteristic zero of
$\mathbb C$. The average fixes every element of the lower fixed space,
which proves surjectivity. This construction needs no finiteness of $R$
or $K$.
