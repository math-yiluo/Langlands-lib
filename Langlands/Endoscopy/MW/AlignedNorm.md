# Norm coordinates from two aligned matrix tori

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, construct the norm on pinned tori by dualizing the
inclusion of the connected fixed torus. `AlignedNormStatement` carries
out this step given an alignment in the matrix model.

Take geometric pinning data $d,d'$ for two groups over a field $F$ of
characteristic zero, a chart automorphism $\theta$ of the first group,
and a matrix endoscopic datum with element $\widetilde s$. Let $A,B$ be
closed representations of the corresponding complex dual tori. Their
values on points in cocharacter coordinates are `TorusMatrix.atPoint`.
Assume the following conditions.

* The image of $A$ lies in the ambient dual group.
* The image of $B$ is the intersection of the image of $A$ with the
  endoscopic dual group.
* On the first torus, conjugation by $\widetilde s$ realizes the action
  of the inverse of the pinned twist.

Then an `AlignedNorm` exists. It gives a closed torus inclusion $j$ with
$A\circ j=B$, together with a `LatticeNorm` whose character map is the
pushforward of cocharacters by $j$. Its pinned automorphism is the
canonical lift of the based twist. For the associated norm map $\xi$,
$B(t)=A(\widehat\xi(t))$, where $\widehat\xi$ is
`TwistedTransferFactor.pullDual`. The inverse twist acts by `pullDual`
of the pinned torus automorphism. These are the torus identities used in
`TwistedTransferFactor.DualChart` in aligned coordinates. No splitting
of the endoscopic extension or existence of the alignment is asserted.
