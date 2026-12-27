# Conditions at infinity on cocharacter residues

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.3, Lemma 3.3.6 (pp. 29–30), describes
the target of the
identification of $\operatorname{Hom}_F(P_{\dot V},Z)$ with
$A^\vee[\dot V]_{0,\infty}$, where $A=X^*(Z)$. For the lattice of a
torus quotient with kernel $Z$ the coefficient group is $\bar Y/Y$.
`allowedResidues` encodes this target in lattice coordinates for any
stable inner subgroup. Its elements are finitely supported families on
base places, indexing the chosen lifts. They have sum zero, vanish at
complex places and satisfy $a_v+\sigma_v a_v=0$ at real places. Here
$\sigma_v$ is the image of conjugation under the decomposition map for
the chosen embedding. The action on the quotient is `residueAction`.

`globalResidues` gives the top rightward arrow of Theorem 3.7.3 for
torsion-free ambient coefficients. It restricts the codomain of
`PlaceSystem.residues` using the following argument. A linear endomorphism
invariant under the stabilizer kills its augmentation relations. If a
representative gives a torsion class in the stabilizer quotient, a nonzero
integer multiple of its image under the endomorphism vanishes. Torsion
freeness gives vanishing of the image itself (`invariant_zero`).

At a complex place the stabilizer is trivial and the identity works. At a
real place every stabilizer element is the identity or $\sigma_v$, so
$1+\sigma_v$ is invariant. Reducing the resulting equalities modulo the
inner subgroup gives exactly the two conditions. Degree zero follows from
`PlaceSystem.degree_residues`. The identification with homomorphisms from
the band is a separate step.
