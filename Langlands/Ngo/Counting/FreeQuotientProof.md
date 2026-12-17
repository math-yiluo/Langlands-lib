# Lifting twisted points and their arrows through a free quotient

`Langlands.Ngo.Counting.freeQuotient` proves
[`FreeQuotientStatement`](FreeQuotient.md). The model is Ngô's comparison
of $[M/P]$ with $[(M/\Lambda)/(P/\Lambda)]$ in *Le lemme fondamental pour
les algèbres de Lie*, §8.1.11 and the paragraph following Lemma 8.1.12,
pp. 139–140 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The proof works with sets and arbitrary groups. It assumes that the kernel
acts simply transitively on each fibre and takes the character on the
quotient as given.

## A label with prescribed endpoints

Let $q:P\to Q$ and $\pi:M\to N$ be the two equivariant projections.
Suppose $a\in Q$ carries $\pi(m)$ to $\pi(n)$. The argument `liftLabel`
chooses $g$ above $a$. Since $gm$ and $n$ lie in the same fibre, some
$k\in\ker q$ carries $gm$ to $n$. Thus $kg$ lifts $a$ and carries $m$ to $n$.
For uniqueness, if $q(g)=q(h)$ and $gm=hm$, then $g^{-1}h$ lies in the
kernel and fixes $m$. The unique such element is the identity, so $g=h$.
This is `uniqueLabel`.

## The projection functor

The projected point $(\pi(m),q(p))$ satisfies the twisted point equation
because $q(p)\tau'(\pi(m))=\pi(p\tau(m))=\pi(m)$. Projection respects the
action on twists since
$$
 q(gp\sigma(g)^{-1})=q(g)q(p)\sigma'(q(g))^{-1}.
$$
Together with equivariance on points, this gives a functor $F$ sending
an arrow labelled $g$ to one labelled $q(g)$. The homomorphism laws for
$q$ give preservation of identities and composition.

* **Faithfulness.** Two arrows with the same image and fixed endpoints
  have labels with the same projection and the same action on the source
  point. `uniqueLabel` identifies them.
* **Fullness.** Given an arrow $F(x)\to F(y)$, lift its label to $g$
  carrying the point of $x$ to the point $n$ of $y$. Then $gx$ and $y$
  project to the same twisted point. Their twists have equal projections
  and both carry $\tau(n)$ to $n$. Applying `uniqueLabel` at $\tau(n)$
  identifies these twists, so $gx=y$.
* **Essential surjectivity.** For $(b,a)$ downstairs choose $m$ with
  $\pi(m)=b$. Now $a\pi(\tau(m))=a\tau'(b)=b$. Lifting $a$ with endpoints
  $\tau(m)$ and $m$ gives $p$ satisfying $p\tau(m)=m$. Thus $(m,p)$
  projects to $(b,a)$ itself.

`Functor.asEquivalence` retains $F$ as the forward functor.

## Weighted cardinality

`IsFinite.of_equivalence` transfers finiteness of the isomorphism classes
and automorphism groups from the target to the source. For a
$\sigma'$-invariant character $\chi$ of $Q$, the identity
$q\sigma=\sigma'q$ makes $\chi\circ q$ invariant under $\sigma$. Its
weight on $(m,p)$ is $\chi(q(p))$, exactly the pullback of the target
weight along $F$. Hence [`weightedCard_pullback`](../../CategoryTheory/GroupoidCardinality/Basic.md)
gives the required equality of sums, including the automorphism denominators.
