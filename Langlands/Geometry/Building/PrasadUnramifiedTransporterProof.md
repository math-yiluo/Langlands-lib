# Galois compatibility by transport of incident chambers

`Langlands.Geometry.Building.prasadUnramifiedTransporter` proves
`PrasadUnramifiedTransporterStatement`. Keep the notation of that statement,
with distinguished apartment map $j$, affine roots $\Psi$, zero subgroup
$Z$ and normalizer $N$. The method adapts the maximal-facet argument in
`ApartmentConjugacyFixingIntersectionProof` to the integer-valuation
quotient and makes an extra affine Weyl adjustment for Galois descent.

## Local signs

At an apartment point $p$, `Agree` compares the signs of two points only
on roots vanishing at $p$. For regular $x$, a short positive displacement
from $p$ toward $x$ gives a regular point $a$ agreeing with $x$ on these
roots. All other signs are the signs at $p$ by local finiteness. Hence $p$
is in the closure of the chamber of $a$. Projecting two regular points
this way and applying `exists_facetRel_fixing` gives an affine Weyl element
fixing $p$ which aligns their signs on the roots through $p$.

Conversely, if an affine Weyl element $w$ fixes $p$ and $x$ agrees with
$wx$ on these roots, $a$ and $wa$ have identical signs everywhere. Indeed,
for the other roots both signs are determined by $p$. The affine Weyl
action on chambers is free, so $w=1$. This is `rigid`.

## The common points

Let $C$ consist of the points $z$ with $t^{-1}j(z)$ in the image of $j$.
The segment lemma `KPApartmentData.smul_apartmentMap_lineMap_of_two_eq`
shows that $C$ is convex. The maximal-rank argument
`exists_maximal_facet_zero` supplies $p\in C$ such that every root
vanishing at $p$ vanishes on $C$. For each $z\in C$ a short positive step
from $p$ toward $z$ therefore lies in the facet of $p$.

The quotient relation supplies $n\in N$ agreeing with $t^{-1}$ on that
facet, with $tn$ in the sharp fixer, hence in $Z$ by
`UnramifiedZeroDatum.sharpFixer_le_zeroPoints`. Agreement extends to
$z\in C$ by comparing the two interpolations at the short step and
cancelling its positive parameter. Likewise any affine Weyl element
fixing $p$ fixes all of $C$, since it fixes the facet of $p$ pointwise.

Align the local signs of $x$ with those of $n^{-1}y$ by such a Weyl
element. Lift it to $b\in Z\cap N$ using
`IntegerValuationBuildingData.affineWeylGroup_le_map_subgroupOf`. Thus
$m=nb$ gives $r=tm\in Z$ fixing $j(C)=U\cap tU$ pointwise, with
$x$ and $m^{-1}y$ agreeing on the roots through $p$.

## Galois discrepancies

For $\sigma$ write $e$ for the apartment action, $d=t^{-1}\sigma(t)$,
$u=\sigma(m)$. Semilinearity and $d\in N$ imply $e(p)\in C$, also for
the inverse automorphism. Hence $r^{-1}\sigma(r)=m^{-1}du$ fixes $j(p)$.
It belongs to $Z$ by Galois stability and acts on the apartment through
an affine Weyl element $w$ by `normalizer_mem_affineWeylGroup_of_mem_zeroPoints`
and `MaximalUnramified.simplyConnectedNormalizerAffineWeyl`.

If $\psi(p)=0$ then $\psi(e(p))=0$. Applying the sign agreement to
$\psi\circ e$ shows that $ex$ and $e(m^{-1}y)$ agree at the walls through
$p$. The signs of $ex$ are those of $x$, and the signs of
$w e(m^{-1}y)=m^{-1}d e(y)$ are those of $m^{-1}y$ by the two stable
chamber hypotheses. Since $w$ fixes $p$, it preserves agreement on these
walls. Combining these equalities gives agreement of $ex$ and $w ex$.
Rigidity yields $w=1$, proving pointwise fixation of the whole apartment.
