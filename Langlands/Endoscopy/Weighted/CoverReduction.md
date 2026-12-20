# Reduction of the product of the centre and the derived cover

`RationalLie.CoverReductionStatement` isolates the integral group
geometry for the ratio of Haar measures in Waldspurger, *À propos du
lemme fondamental pondéré tordu* (2009), §4.4, pp. 144–146. The source
fixes the unramified centre and its canonical Haar measure on p. 144,
and uses the ratio one on p. 146. This statement formulates sufficient
geometric inputs for the congruence subgroup method of
`CentralProjection.CongruenceProduct`. It is a derived assertion and
this module does not prove it.

Over a characteristic zero nonarchimedean local field let $H\to D\to G$
be the simply connected cover of the derived subgroup followed by its
inclusion. Write $i$ for the composite. Take reductive integral models
$M$ of $G$ and $N$ of $H$ with an integral extension of $i$ and with
$N(\mathcal O)$ the full inverse image of $M(\mathcal O)$. Impose
`WaldspurgerGroupBound F G` from §2.1. The conclusion is the existence
of `CoverReduction i M N`.

In particular one must find a closed central torus with Lie image the
Lie centre and a reductive model mapping to $M$. All three models must
have smooth reduction coordinates for their actual reduction maps. On
geometric residue points the product of the two reduced morphisms must
be a Frobenius equivariant surjection with finite kernel. On integral
points above the first congruence subgroup the product must have the
formally étale fibre coordinates and identity reductions specified in
`EtaleProductFibers`. The assertion uses no additional prime exclusion.
These conditions allow the finite residue count and the Hensel lifting
of the product to be used for the same integral groups.

`CentralizerCover.TorusModel.exists_reduction` proves the specialization
of this statement to the connected centralizer of the prime-to-residue-
characteristic part. The level of the model chosen for the faces agrees
with the level of the original cover model. Transitivity with the
inverse image equality for that model gives the required level equality.
The bound is `CentralizerPoint.bound`, inherited from the ambient group.
