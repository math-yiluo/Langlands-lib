# Cap products on common pro-étale germs

In the argument of Ngô, Proposition 7.7.4, one needs the cap operations to
respect the action at the generic point. Here is a sufficient condition at
any point $x$ of a scheme with Noetherian underlying space. Write $T$ for a
coefficient module, $A$ for the complex and $r:T_{\bar x}\to W$ for a linear
map to the space of generators of an exterior action on the total stalk of $A$.

`HasCapOnGerms` asks for each ordinary degree $m$ for a pairing of abelian
presheaves from $T$ and $H^m(A)$ to $H^{m-1}(A)$. For sections on a common
object with a lift of $\bar x$, its germ must compute the cap by the image
under $r$ of the first germ. The map $r$ need only be given on this fibre.
Existence of these pairings and the formula for the given exterior action are
hypotheses.

`exists_common_germs` represents any pair of fibre elements on one such
object. Take representatives separately, refine them in the cofiltered
category of elements of the point and use the restriction identity for germs.
The residue Galois group acts on a germ by changing its lift, as expressed by
`residueRepresentation_germ`. Apply the pairing formula at both lifts to
obtain equivariance on one homogeneous input. If $r$ is surjective and
intertwines the residue action with an action on $W$, this covers every
generator. Direct sum induction gives `HasCapOnGerms.equivariant` on the total
stalk.

For a retract $C$ of $A$, the maps on total stalks commute with residue
Galois by naturality in each ordinary degree. The retraction exhibits the
inclusion as injective. Thus if the inclusion respects the exterior action,
`HasCapOnGerms.equivariant_retract` proves the same cap identity on $C$.
This applies to a stable summand with an induced action, with no choice of
new pairings for its cohomology sheaves.
