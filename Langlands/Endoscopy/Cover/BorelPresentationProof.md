# Exactness of the presentation on rational points

`borelPresentation` proves `BorelPresentationStatement`. The sequence is
that of T. Kaletha, *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, Lemma 2.3.2 and Construction 2.3.3, pp. 21–22.
The proof keeps the rational factorization and the properties of the
conjugation action as explicit inputs.

## The semidirect product

`BorelPresentation.topologicalGroup` checks continuity of multiplication
and inversion in the two coordinates using joint continuity of the action.
`BorelPresentation.leftEquiv` exhibits the inverse to the inclusion of $C$
into the kernel of projection to $T$ by taking the first coordinate.

`BorelPresentation.present` works with groups and maps $i:U\to C$,
$d:U\to T$, $p:C\to G$ and $j:T\to G$, with $T$ commutative. The
compatibility of $\alpha$ with conjugation by $j(t)$ gives a homomorphism
$r(c,t)=p(c)j(t)$. Since $\alpha$ fixes $i(U)$, the map
$l(u)=(i(u),d(u)^{-1})$ is multiplicative. Its image is central because
$\alpha(d(u)^{-1})$ is conjugation by $i(u)^{-1}$, so the first coordinate
of $l(u)(c,t)$ is $ci(u)$, also the first coordinate of $(c,t)l(u)$.

The equality $pi=jd$ puts that image in the kernel of $r$. Conversely,
$r(c,t)=1$ gives $p(c)=j(t^{-1})$, so the pullback condition supplies
$u$ with $i(u)=c$ and $d(u)=t^{-1}$. Thus $l(u)=(c,t)$. The continuous map
$l$ is an embedding since its first coordinate is an embedding, and its
image is closed as the kernel of $r$. Rational factorization makes $r$
surjective. The product is second countable and locally compact, hence
$\sigma$-compact, and the locally compact Hausdorff target is Baire. The
open mapping theorem for topological groups now makes $r$ open.

## Specialization to a Borel pair

`exists_admissibleChoice` takes a maximal torus in a rational geometric
Borel, keeping the derived cover from an arbitrary choice.
`scTorusPoints_pullback` applies the universal property of the preimage
square to a point of the simply connected cover and a point of the torus
with the same image. This gives the required lift to the preimage torus.
The inclusion of the latter into the simply connected group is a closed
immersion by base change, so it embeds the rational points. Morphisms give
continuous maps and finite affine coordinates supply local compactness
and second countability where needed.

The second projection and its section give the torus maps in the
presentation. Multiplying $l(u)$ by the section of $d(u)$ yields $(i(u),1)$,
as required by the identification of the simply connected factor. Finally
`quasiSplit` applies to this presentation for each separable closure,
retaining its hypotheses on the ordinary torus correspondences and
bounded cochain lifting.
