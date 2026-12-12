# Compact representatives for a lifted elliptic torus

Flicker and Kazhdan normalize the elliptic inner product using the total volume of
the quotient of the lifted torus by the center of the covering group. The module
proves that this quotient is compact for a regular elliptic centralizer in
`GL_r(F)` and a cocycle cover by the `n`-th roots of unity with local splitting data.
[Flicker–Kazhdan, *Metaplectic correspondence*, §24, pp. 93–94](https://www.numdam.org/item/PMIHES_1986__64__53_0/)

For a regular elliptic element `g`, the theorem
`BaseChange.exists_isCompact_scalar_mul_glCentralizer` gives a compact set `K`
in its centralizer whose scalar translates cover the centralizer. The definition
`ellipticTorusCompactWindow` takes the preimage of the translates of `K` by chosen
scalar representatives of `Fˣ / (Fˣ)^n`. This quotient is finite by
`GaloisCohomology.Local.finiteIndex_range_powMonoidHom` since `(n : F) ≠ 0`.
The preimage of the finite union is compact because the cover projection is
proper (`isProperMap_projection`).

Every `a ∈ Fˣ` is the product of its chosen representative and an `n`-th power.
The lift of the scalar matrix given by that power lies in the center of the
ambient cover by `scalarPowerLift_mem_center`, which uses the exponent bound on
the central kernel. Dividing by the central lift brings the original element
into the window without changing its coset. The quotient is therefore the
continuous image of the compact window, as proved in
`compactSpace_ellipticTorusLift_centralQuotient`.
