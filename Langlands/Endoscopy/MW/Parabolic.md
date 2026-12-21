# Parabolic pairs and their twisted normalizers

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.1 p. 3 and I.3.1 pp. 51, 54–56
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
define a parabolic space and its Levi space using a parabolic pair $(P,M)$.
The example I.3.1(2) shows why the parabolic must be retained even when
$M$ is fixed.

`ParabolicPair G` uses a connected reductive group over a field, a parabolic
inclusion $i:P\to G$ and a [rational Levi](../../GroupScheme/Rational/LeviSubgroup.md)
$l:M\to P$. Write $m=i\circ l$. Take the rational chart of
[AlgebraicOrbit](../SimultaneousTransfer/AlgebraicOrbit.md) with origin action
$\theta$. For any subgroup functor $D$, `twistedNormalizer θ D T` tests
preservation of $D$ by $\operatorname{Int}(z)\theta$, after every pullback
$U\to T$ of the point $z$. On $U$ membership of a point and of its transform
must be equivalent. The automorphism is invertible, so this tests equality of
subgroups. `parabolicPoints` uses $D=i(P)$ and `leviPoints` imposes the same
condition also for $D=m(M)$. These definitions make sense even if the
normalizers are empty.

`Origin` records a rational point $z$ and the restrictions of
`adjointAt θ z` to $P$ and $M$. `LeviSpace θ` presents a pair with one such
origin. `ParabolicSpacesStatement` asks for the following consequences of
rational Levi conjugacy and the self-normalization of $P$ in $G$ and $M$ in $P$.

* A rational point of the parabolic normalizer suffices to obtain an origin
  for the pair. Every rational point of the simultaneous normalizer can
  serve as the origin, and every origin lies there.
* For either inclusion $j=i,m$, `translateInclusion` sends $x$ to $j(x)z$.
  It identifies the group with its twisted subspace on all tests and respects
  pullback. If $\beta$ is the restricted origin action, the two-sided law is
  $j(gx\beta(h))z=j(g)j(x)z\theta(j(h))$. Thus on rational points these are
  the actions of `rationalTwist β` and `rationalTwist θ`.
* At the identity twist the two normalizers are the images of $P$ and $M$
  themselves on every test.

This file states the construction for rational parabolic pairs over arbitrary
fields. No finiteness assumption on the outer action or condition on the
character is needed here. Passage from geometric nonemptiness to a rational
point of the parabolic normalizer is a separate question.
