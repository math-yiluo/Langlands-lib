# Restricting a covering Levi inside the original ambient cover

`Langlands.Endoscopy.Weighted.leviCoverRestriction` proves
[`LeviCoverRestrictionStatement`](LeviCoverRestriction.md). The proof keeps the
same ambient group and simply connected cover when passing to the smaller
Levi. This is the convention for the subscript $\mathrm{sc}$ in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.2, pp. 148–150, used again
in §5.4, pp. 153–154. The argument below derives the group scheme comparison
from the Library's results on centralizers and split tori.

## Two inverse images of one centralizer

Write $J=d\circ\pi$ for the ambient map $C\to D\to G$, where $D$ is the
derived subgroup of $G$ and $\pi$ is its simply connected cover. Unpacking
[`IsAmbientLeviCover`](DiagramLeviCover.md) gives inclusions $m:N\to G$ and
$c:P\to C$ and a split subtorus $a:A\to G$ with
$$
J\circ c=m\circ f,\qquad m(N)=Z_G(a),\qquad c(P)=J^{-1}(m(N)).
$$
All ranges, inverse images and centralizers here are subgroup functors on
arbitrary test schemes. Put $\psi=m\circ f\circ\chi=J\circ c\circ\chi$ and
$Z=Z_G(\psi)$. The lemma `torusCentralizer_gm_eq_dynamicCentralizer`
identifies the two definitions of the centralizer of a cocharacter.

Pulling $Z$ back through the monomorphism $m$ gives $j(S)=m^{-1}(Z)$ by
`torusCentralizer_comp_comap_of_mono`. On the covering side, pull $Z$ back
successively through $d$, $\pi$ and $c$. The outer two steps use the same
monomorphism lemma. The middle step uses
[`IsCentralIsogeny.torusCentralizer_comap`](../../GroupScheme/CentralIsogeny/TorusCentralizerReflection.md)
with source torus $\mathbb G_m$. Thus
$$
i(R)=c^{-1}(J^{-1}(Z))=f^{-1}(m^{-1}(Z))=f^{-1}(j(S)).
$$
In particular $f\circ i$ has range in the subgroup represented by $j$.
`SubgroupFunctor.IsRepresentedBy.factorHom` gives $q:R\to S$ with
$j\circ q=f\circ i$. The monomorphism $j$ makes this factorization unique.

## A split subtorus for the smaller Levi

Since $\psi$ factors through $m$, its values commute with those of $a$.
The helper `exists_splitSubtorus_centralizer_inf` forms the homomorphism
$A\times\mathbb G_m\to G$ given by $(x,y)\mapsto a(x)\psi(y)$ and takes
its closed split torus image $t:T\to G$. The ambient group is affine, so
[`DominantFactorization.torusCentralizer_eq`](../../GroupScheme/Rational/TorusCentralizerImage.md)
identifies the centralizers of the image and of the product map. Restricting
along the two factor inclusions gives one containment. Conversely, a point
centralizing both factors after every refinement centralizes their products
there. Hence $Z_G(t)=Z_G(a)\cap Z$. This works even for a trivial cocharacter.

For a subgroup given by an inverse image, `range_comp_eq_inf_of_range_eq_comap`
expresses its image as an intersection with the range of the map. Applying
this to the two inverse images above gives
$$
(m\circ j)(S)=m(N)\cap Z=Z_G(t),\qquad
(c\circ i)(R)=c(P)\cap J^{-1}(Z)=J^{-1}((m\circ j)(S)).
$$
The composite $m\circ j$ is monic. Since $P$ is affine, the represented
dynamic centralizer inclusion $i$ is closed by
`Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer`, so
$c\circ i$ is closed as well. Together with $J\circ c\circ i=m\circ j\circ q$,
these facts give `IsAmbientLeviCover` for $q$ without any lifting assumption
on rational points.
