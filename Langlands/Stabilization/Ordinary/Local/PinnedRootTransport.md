# Transport of rank-one homomorphisms for the inverse auxiliary embedding

`Langlands.Stabilization.Ordinary.Local.PinnedRootTransportStatement`
isolates the two sign calculations in Arthur, *A stable trace formula III*,
§6, proof of Lemma 6.2, pp. 82–84. It uses a rank-one homomorphism
from `Langlands.Endoscopy.Parameter.SL₂` in place of a chosen root vector.

Let $\Omega$ act on a set $A$ and suppose each orbit meets $D\subseteq A$.
The model is the action of the extended Weyl group on the roots, with
$D$ the simple roots. Take an equivariant map $r:A\to\Omega$ for the
conjugation action on the target, modelling the reflection in a root.
In a group $H$ with abelian subgroup $T$, assume the representatives
$n(g)$ satisfy
$$
n(g)n(h)=u\,n(gh),\qquad u\in T[2].
$$
Here $T[2]$ consists of the elements whose square is one. This is the
multiplication property used in Arthur's argument from Langlands and
Shelstad, *On the definition of transfer factors*, Lemma 2.1.A, p. 9.

Fix $s\in\mathrm{SL}_2(\mathbb C)$. For $a\in D$, take homomorphisms
$f_a:\mathrm{SL}_2(\mathbb C)\to H$ sending $s$ to $n(r(a))$.
Assume conjugation by $n(g)$ carries $f_a$ to $f_{ga}$ whenever both
$a$ and $ga$ are in $D$. Values of the input family off $D$ are unused.
Springer, *Linear algebraic groups*, second edition, Proposition 9.3.5,
pp. 163–164, gives the simple-to-simple transport on positive root
subgroups. Compatibility on the **whole** rank-one homomorphism is
an explicit stronger hypothesis here.

The conclusion gives an extension $F$ obtained by transporting from
$D$. For every $g,a$ there is a single $u\in T[2]$ such that
$$
\operatorname{Int}(n(g))F_a=\operatorname{Int}(u)F_{ga}.
$$
The two sign conclusions are as follows.

* $F_a(s)n(r(a))^{-1}\in T[2]$. This compares lifts of a reflection.
* Suppose $\operatorname{Int}(m)F_a=F_{ga}$ and
  $t=mn(g)^{-1}\in T$. Every character $T\to\mathbb C^\times$ trivial
  on the pointwise centralizer in $T$ of the image of $F_{ga}$ has
  $\chi(t)^2=1$. This is the character comparison used on the Weil
  section, when the target root is simple for the endoscopic group.

The statement does not construct an algebraic pinning, normalizer
representatives, or a compatible Weil action. Applying the comparisons
to a particular endoscopic datum requires those constructions and the
indicated centralizer property of its root characters.
