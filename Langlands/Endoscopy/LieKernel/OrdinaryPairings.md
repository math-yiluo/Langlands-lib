# Invariant pairings for ordinary endoscopy

Use the [ordinary endoscopic context](../LieTrace/OrdinaryGeometry.md) for three connected reductive groups over a nonarchimedean local field of characteristic zero. Here $G$ is the inner form, $S$ the quasi-split group and $H$ its endoscopic group.

Assume [`C.CarriesRoots`](OrdinaryRoots.md). Each pinned root of $H$ must be
the pullback of a root of $S$ whose coroot is the image of the corresponding
coroot of $H$. This intertwines the respective reflections.

`OrdinaryPairingsStatement` asserts that $\mathfrak g(F)$ admits an invariant, nondegenerate symmetric bilinear form. For every such form $B$ there are forms $D,E$ of the same kind on $\mathfrak s(F),\mathfrak h(F)$, respectively, satisfying two simultaneous conditions.

* For any two regular torus charts for $G,S$ and any rational torus isomorphism given geometrically by the inner twist followed by conjugation as in `InnerAt`, the induced Cartan map is an isometry from $B$ to $D$.
* For every `ImageAt` from $H$ to $S$, including images outside the range of $G$, the induced Cartan map is an isometry from $E$ to $D$.

In both cases the statement includes existence of a linear equivalence between rational Cartans satisfying `RegularChart.Induces`. This condition identifies its action on the whole Cartan with the differential of the specified torus isomorphism. The forms are chosen before the charts.

J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.6, pp. 88–89 transports a given form through the inner twist and then uses the correspondence of pinned tori and invariant extension to obtain the endoscopic form. See also *Le lemme fondamental implique le transfert* (1997), §1.1, pp. 153–154 and §2.5, p. 162. The nonemptiness clause makes the initial choice explicit. It is a separate existence assertion implicit in fixing a pairing, for example via the trace form of a faithful representation in characteristic zero. The isometries are the pairing part of the [compatible kernel construction](OrdinaryExistence.md).

## Why matching coroots alone fails

Take split $G=S=\mathrm{GL}_2$ with the identity twist, trivial cochain,
the usual simply connected cover of the derived group and trivial endoscopic
datum on the dual side ($s=1$). Take split $H=\mathrm{SL}_2\times\mathbf G_m$
with torus coordinates $(s,u)$ for $(\operatorname{diag}(s,s^{-1}),u)$.
Write $\nu_1,\nu_2$ for the coordinate cocharacters and set
$f_1=\nu_1+\nu_2$, $f_2=\nu_2$. Map $f_1,f_2$ to the standard diagonal
cocharacters $e_1,e_2$ of $S$. The positive coroot $f_1-f_2$ maps to
$e_1-e_2$. Using $j_H=j_S\circ(\ell^\vee)^{-1}$ on the dual tori
identifies the dual roots and allows the same dual root homomorphisms,
with trivial Galois actions. But the positive root of $H$ in the dual
basis is $(2,0)$, whereas the root of $S$ pulls back to $(1,-1)$.
This example concerns the coroot conditions of the formal context.

Consider the two admissible maps
$$
a(s,u)=\operatorname{diag}(s,u/s),\qquad
(a\circ w_H)(s,u)=\operatorname{diag}(s^{-1},us).
$$
The first uses the pinned tori directly. For the second, conjugate the
source torus by the Weyl representative
$\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ in $\mathrm{SL}_2$.
Their differentials send the same regular
$y=(\operatorname{diag}(1,-1),1)$ to the regular elements
$z=\operatorname{diag}(1,0)$ and $z'=\operatorname{diag}(-1,2)$.
`RegularChart.Induces` fixes these images. The identity inner charts
identify $D$ with $B$ on the diagonal. For $B(X,Y)=\operatorname{tr}(XY)$
the two isometries would give
$$
E(y,y)=B(z,z)=1,\qquad E(y,y)=B(z',z')=5,
$$
which is impossible in characteristic zero. The [kernel existence
obstruction](OrdinaryExistence.md) also rules out choosing a different form.
