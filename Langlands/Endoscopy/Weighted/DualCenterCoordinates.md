# Dual torus coordinates for twisted endoscopic centralizers

These definitions give a common language for the groups and centre calculations of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §3.1, pp. 135–136 and §6.3, pp. 159–161, 170 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). The choice of coordinates and the scheme-theoretic formulation are internal.

## Torus coordinates

For a based datum $D$ with cocharacter lattice $Y_D$, `DualTorus D` consists of the characters $Y_D\to\mathbb C^\times$. `dualProjection f` is precomposition with an integral map $f:Y_E\to Y_D$. In particular the inclusion of the barred coroot lattice in $Y_D$ gives the map $\widehat\tau_{\rm ad}$ of p. 161. The definition does not require $f$ to be injective.

`dualNeutral D S` takes the connected component of the identity in a subgroup $S$ of this torus for the topology of pointwise convergence, then maps it into the torus. This uses the usual complex topology, with values in the units of $\mathbb C$. For an algebraic subgroup these are the usual complex coordinates in which to take the neutral component. No equivalence between topological and scheme-theoretic components is asserted here.

## Embedded dual groups

`DualPlacement D H` specifies a closed embedding $\widehat H\to\widehat D$ of the complex dual group schemes together with a surjective restriction on torus characters $Y_D\to Y_H$. The equation on `dualSection` requires the corresponding homomorphism `onTorus` to describe the given embedding on torus points. `ambient` uses the identity throughout. `center` maps the full dual centre into these coordinates. `fixedCenter ρ` first takes invariants for the pinned action of $\Gamma$ on $H$ and then maps to the ambient coordinates. This allows the actions for different groups in §6.3 to differ.

For placements $i$ of $\widehat H$ and $m$ of $\widehat M$ in $\widehat D$, `i.IsInduced m θ s` expresses
$$
i(\widehat H)=\operatorname{Cent}_{m(\widehat M)}(s\widehat\theta)^0.
$$
It requires a smooth affine closed subgroup $C$ of $\widehat M$ whose points on every complex scheme are exactly those $g$ with $m(g)s=s\widehat\theta(m(g))$. An isomorphism $\widehat H\simeq C^0$ must recover the specified embedding $i$ by composition. The action in this equation is `dualPinnedAction` for the based automorphism $\theta$. The predicate describes the geometric centralizer only. Galois actions, ellipticity and the particular parameter are specified separately when using it.
