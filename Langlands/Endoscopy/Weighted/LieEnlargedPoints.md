# Geometric points of a central enlargement in character coordinates

For a lattice $M$ with a $\Gamma$-action $\rho$, `LieLatticePoints` uses
$\operatorname{Hom}(M,K^\times)$ as the group of geometric torus points.
Given $\pi\colon\Delta\to\Gamma$ and a multiplicative action on $K^\times$,
`coords_smul` expresses the action as

$$
(g a)(x)=g\bigl(a(\rho(\pi(g)^{-1})x)\bigr).
$$

In the intended application $\pi$ restricts automorphisms of the geometric
field to a finite splitting field. The type keeps the action parameters so
that two copies of the same group can carry the different actions of a
`LieTorusTwist`.

## Original, central and quotient tori

Write $X$ for the original character lattice and $Q$ for its root lattice.
Use the enlarged lattice $Q\times X$ of `ConnectedCentreDatum`. Dualizing
its character maps gives the following formulas.

* `incl` sends $a$ to $(q,x)\mapsto a(q+x)$.
* `centre` sends $z$ to $(q,x)\mapsto z(x)$.
* `quotient` sends $f$ to $q\mapsto f(q,-q)$.

`incl_smul` and `centre_smul` follow from the two projection identities of
`LieTorusTwist.charMap`. Surjectivity of character restriction gives
`incl_injective`. The kernel of `quotient` is the image of `incl`, since
$(q,x)=(0,q+x)+(q,-q)$. The intersection of `incl` and `centre` amounts
to equal coordinates with trivial restriction to $Q$, by evaluation at
$(0,x)$ and $(q,0)$. Finally, `centre_cover` uses `Ngo.Local.imageDual` for
the injective map $Q\to X$, $q\mapsto -q$. Over an algebraically closed
field every character on $Q$ extends along this map, so every quotient
point is the image of a central point.

## The two tori for conjugation

`LieTorusTwist.auxiliaryTori` constructs `LieAuxiliaryTori` using the pinned
and torus actions on the same enlarged lattice. It takes an equivariant
pinned homomorphism into the group and an equivariant character chart on the
geometric points of the stabilizer torus. The compatibility condition `agree`
requires that points killing $Q$ map to central elements with the same
coordinates under the stabilizer identification of `LieOrbitFactor`.
The intersection calculation gives the required compatibility of the two
central inclusions. This construction works with geometric points and leaves
rationality and integrality of particular lifts to separate arguments.
