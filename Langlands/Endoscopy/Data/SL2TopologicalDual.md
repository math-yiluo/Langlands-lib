# Topological L-isomorphisms for the quadratic norm-one torus

Let $E/F$ be quadratic in characteristic zero and let $\tau:E\to K$ be an
embedding into a separable closure. Write $Y$ for the cocharacter lattice of
$T=\operatorname{Res}^1_{E/F}\mathbf G_m$ over $K$. Give
$\widehat T=\operatorname{Hom}(Y,\mathbf C^\times)$ the topology of pointwise
evaluation `Langlands.Endoscopy.evaluationTopology`. The topology
`dualWeilTopology` on $\widehat T\rtimes W$ is transported from the product
along the underlying bijection. Both topology instances are local to the module.

The map `dualCoordinateHomeo` evaluates at the generator whose coordinate at
$\tau$ is one. This is continuous by the definition of the topology. Each
coordinate of the inverse is an integral power and hence continuous.
Consequently the diagonal embedding $t\mapsto\operatorname{diag}(t,1,t^{-1})$
is continuous in these coordinates. Conversely, continuity after this embedding
suffices to deduce continuity into $\widehat T$. Indeed, the first and last
diagonal entries supply the complex value and its inverse, exactly the two
coordinates in the units topology.

For an open subgroup $W_E$ of index two given by the stabilizer of $\tau$,
`normOneLHomeo` and `kalethaLHomeo` upgrade the respective isomorphisms of
`Langlands.Endoscopy.Data.SL2NormOneDual`. The second uses the exchange
matrix in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on
SL₂*, Examples 3.14 and 3.37, pp. 65 and 74. Both formulas take the form
\[
 (z,w)\longmapsto (\iota_\tau(z)\sigma(w),w).
\]
The chosen lift $\sigma$ is constant on each of the two open cosets. Thus
both maps are continuous. For the inverse, projection to $W$ recovers $w$.
Multiplying the matrix on the right by $\sigma(w)^{-1}$ recovers
$\iota_\tau(z)$ continuously, so the preceding coordinate calculation gives
continuity of the inverse.

For a nonarchimedean local field `localKalethaLHomeo` takes the actual Weil
projection and the subgroup `weilStabilizer`. The formula in
`localKalethaLHomeo_apply` preserves the projection to the Weil group and
uses `kalethaSwap` off the stabilizer. The theorem
`localKalethaLHomeo_quadraticKappa` identifies the image of the dual sign with
$(s,1)$. Finally `localLGroup_isTopologicalGroup` transports continuity of the
group operations from the subgroup of the matrix product along this isomorphism.
