# Displacement in a rational parabolic

`ParabolicDisplacementStatement` concerns an affine group $G$ of finite type
over a nonarchimedean local field $F$ of characteristic zero. The untwisted
`LeviCoordinates` $C$ supply connected reductivity of $G$, a rational parabolic
with Levi $L$ and unipotent radical $U$, and Haar measure $du$ on the subgroup
$U(F)$ in $G(F)$. Write $i$ for the differential of the Levi inclusion and
$\mathfrak u$ for the range of the differential of the radical inclusion.
The map $(Z,N)\mapsto iZ+N$ from $\mathfrak l\times\mathfrak u$ into
$\mathfrak g$ is a closed embedding for the local field topologies.

The second assertion chooses **one** additive Haar measure $dN$ on
$\mathfrak u$. For every $z\in\mathfrak l$ with $iz$ regular in $G$ and every
$l\in L(F)$ put $Z=i(\operatorname{Ad}(l^{-1})z)$. Then `LieParabolic.Matches`
requires the following equality of measures on $\mathfrak g$,
$$
 (u\mapsto\operatorname{Ad}(u^{-1})Z-Z)_*du
   = \frac{|D_L(z)|^{1/2}}{|D_G(iz)|^{1/2}}\,(\mathfrak u\hookrightarrow\mathfrak g)_*dN .
$$
Regularity here requires a nonzero Lie discriminant and a maximal torus
representing the full element centralizer. The discriminant is the determinant
of the adjoint endomorphism modulo its kernel, with residue-normalized absolute
value in the displayed formula.

This is a measure ingredient for the parabolic descent in J.-L. Waldspurger,
*Une formule des traces locale pour les algèbres de Lie p-adiques* (1995),
III.3, (1) and (d), p. 49, used also for (f), p. 50. Compare I.5–6, p. 45,
for the discriminant and the local exponential convention on measures.
Here the scale of $dN$ is chosen relative to the given $du$. The assertion
does not identify it with a measure separately prescribed by an exponential map.

For the derivation, a defining cocharacter separates the zero and positive Lie
weights, giving injectivity and hence the closed embedding in finite dimension.
`Weighted.RationalDisplacement.lintegral_displacement_eq` gives the Jacobian
when a positive compact set in the radical and its image in homogeneous
coordinates both have mass one. Transport along the subgroup identification
and scale both measures by the same constant to recover the chart Haar measure.
