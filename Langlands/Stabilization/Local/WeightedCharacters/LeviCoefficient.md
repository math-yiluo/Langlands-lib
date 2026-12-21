# The Levi coefficient as a single index

`LeviCoefficientStatement` states the corollary of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.1, “Rappel”,
printed p. 1175 (PDF p. 614). Let $G'$ and $M'$ be elliptic endoscopic
data for $\widetilde G$ and $\widetilde M$ with $M'$ a Levi of $G'$.
In compatible dual coordinates put

$$
T=(Z(\widehat M)^{\Gamma_F,\widehat\theta})^0,\qquad
A=Z(\widehat G)\cap T,\qquad B=Z(\widehat G')\cap T .
$$

Then $A\subseteq Z(\widehat G')$ and the coefficient is
$$
i_{\widetilde M}(\widetilde G,G')=[B:A]^{-1}.
$$
The formal statement includes finiteness of this index and the intermediate
order identity $b(G,G')=[B:A]\,b(M,M')$. Here $b(G,G')$ is
[`barredCentreOrder`](../../Coefficient/Geometry.md), the index in
$Z(\widehat G')^{\Gamma_F}$ of its intersection with
$Z(\widehat G)^{\Gamma_F}$. Thus the normalization is precisely
[`iLevi D E`](../../Coefficient/Global.md) in ambient-first order,
with no determinant adjustment. The finite-index assertion is written
as a nonzero natural number because `relIndex` uses zero for infinite index.

## Coordinates and hypotheses

`D` and `E` are [matrix endoscopic data](../../../Endoscopy/Data/Basic.md).
The fixed points in `fixedG` and `fixedH` centralize the corresponding
extension of $W$. This includes centrality in the dual group and invariance
under lifts. `twistFixed` additionally imposes commutation with the matrix
of the twist **before** taking the identity component. Components are in
the complex topology.

The statement spells out the compatibility needed from the Levi inclusions.
One uses a common faithful matrix realization, or a continuous injective
matrix group homomorphism $\iota$ to compare realizations. Every element
of the endoscopic extension for $M'$ maps into that for $G'$ over the same
element of $W$. In a common realization $\iota$ can be the identity.

`HasFixedCentreCoordinates` expresses the two pairs of fixed centres in
the torus coordinates of
[`IsLeviCenterPair`](../../../Endoscopy/Weighted/LeviCenterProduct.md).
The group `U` imposes the simple coroot equations for the Levi and `V`
imposes all the simple coroot equations. Both impose invariance under the
same finite group of based automorphisms. The map `f` evaluates these
coordinates in the Levi realization, continuously for pointwise evaluation.
Its image on `U` is the prescribed Levi fixed centre, and $\iota\circ f$
maps `V` onto the ambient fixed centre. For $(G,M)$ the finite action
includes the twist and Galois action. For $(G',M')$ it is the Galois
action. These coordinate hypotheses give the meaning of a standard Levi
pair needed here. They make no assumption about a factorization of the
fixed centres, finiteness of the indices or the value of the coefficient.
