# Polynomial coordinates on the rational points of a dynamic unipotent subgroup

The module `Langlands.GroupScheme.Dynamic.UnipotentRationalCoordinates`
(namespace `Langlands.GroupScheme.Dynamic.RationalCoordinates`) puts
coordinates on the rational points of the dynamic unipotent subgroup
\(U_G(\chi)\) of a cocharacter \(\chi\) of an affine group \(G\) over a field
\(k\), and on its Lie algebra \(\mathfrak u \subseteq \mathfrak g\).
The coordinates on points give a bijection over the field and a homeomorphism
when \(k\) is a topological ring. This module is the field-level counterpart
of the integral-model modules
[`IntegralModel.DynamicUnipotentCoordinates`](../IntegralModel/DynamicUnipotentCoordinates.md)
and [`IntegralModel.DynamicUnipotentTransport`](../IntegralModel/DynamicUnipotentTransport.md): there points of \(G\) are read
in an integral model over \(\mathcal O\) through `modelTransport`; here they are
read in the corepresented model of \(G\) itself over \(k\) through
`GradedCoordinates.modelPoint` (module `UnipotentGradedCoordinates`), which is
an injective group homomorphism \(G(A) \to G_{\mathrm{model}}(A)\) for every
\(k\)-algebra \(A\), natural in \(A\) (`modelPoint_naturality`).

Notation: `Affine.cocharacter χ` is the cocharacter of the corepresented model
attached to \(\chi\); `unipotentFunctor (Affine.cocharacter χ)` and
`unipotentCorepresentation (Affine.cocharacter χ)` are the corepresented
dynamic unipotent group \(U_{\mathrm{model}}\) and its coordinate algebra
`coordAlgebra G χ` \(= B/J\) (module `UnipotentPrimitiveCoordinate` and its
imports). `baseTest k` and `dualTest k` are \(k\) and \(k[\varepsilon]\) as test
algebras.

## Membership read in the model

`modelPoint_mem_unipotent_iff` and `modelPoint_mem_centralizer_iff`: for a
point \(x\) of \(G\) over a \(k\)-algebra \(A\), `modelPoint G A x` lies in the
dynamic unipotent subgroup (resp. the centralizer) of `Affine.cocharacter χ`
exactly when \(x\) lies in \(U_G(\chi)\) (resp. \(Z_G(\chi)\)). Both follow from
`unipotent_eq_comap_of_iso` and `centralizer_eq_comap_of_iso` applied to the
isomorphism `AffineCoordinates.groupSchemeIso G`.

## Existence of coordinates

For smooth \(G\) the coordinate algebra of the model is smooth over \(k\)
(`smooth_coordinates`, via `DynamicSmooth.smooth_algSpec_iff`). Then
`exists_coordinates` supplies \(y_1,\dots,y_n \in B/J\), each homogeneous of
some weight \(d_j > 0\) for the coaction of \(\mathbb G_m\), such that
`MvPolynomial.aeval y` is bijective
(`Corepresented.exists_homogeneous_unipotent_coordinates`).

## Points

- `baseMulEquiv`: \(G(k) \cong G_{\mathrm{model}}(k)\), \(p \mapsto\)
  `modelPoint G (baseTest k) (toBase (baseTest k) ≫ p)`; it maps \(U_G(\chi)(k)\)
  onto the \(k\)-points of \(U_{\mathrm{model}}\) (`baseMulEquiv_mem_iff`).
- `subgroupMulEquiv`: the group isomorphism
  \(U_{\mathrm{model}}(k) \cong U_G(\chi)(k)\), where the right side is the
  subgroup `(Dynamic.unipotent χ).carrier (Over.mk (𝟙 _))` of \(G(k)\).
- `unipotent_ext`: points of \(U_{\mathrm{model}}\) over any \(A\) with the
  same \(y\)-coordinates are equal.
- `pointEquiv`: \(U_G(\chi)(k) \simeq k^n\), reading the \(y\)-coordinates
  (`pointCoord`); its inverse sends \(v\) to the point `coordPoint` whose
  \(y\)-coordinates are \(v\) (`coord_coordPoint`).
- For any topology on \(k\), give \(G(k)\) the point topology
  `rationalPointTopology k G.X` and \(U_G(\chi)(k)\) the subspace topology.
  The coordinate map `pointEquiv` is continuous (`continuous_pointEquiv`)
  because each coordinate evaluates a regular function (`continuous_toBase_comp`).
- When \(k\) is a topological ring, polynomial evaluation in \(v\) is
  continuous. This proves continuity of the inverse (`continuous_pointEquiv_symm`).
  The homeomorphism `subgroupCoordinates : kⁿ ≃ₜ U_G(χ)(k)` sends \(v\)
  to the point with coordinates \(v\), and its inverse reads the coordinates
  (`subgroupCoordinates_symm_apply`).

## Linear coordinates on the Lie algebra

- `isAffineHom_unipotentGroup`: \(U_{\mathrm{model}}\) is affine over the base.
- `lieCoordEquiv`: the Lie kernel of the scheme `Affine.unipotentScheme χ`,
  read through the \(\varepsilon\)-parts of the \(y\)-coordinates
  (`Corepresented.lieKernelCoordEquiv`); `lieSpaceEquiv` is its inverse.
- `targetMapLinear_unipotentHom_injective`: the differential of the closed
  immersion `Affine.unipotentHom χ` is injective.
- `unipotentLieEquiv : kⁿ ≃ₗ[k] 𝔲`, onto
  `LinearMap.range (Lie.targetMapLinear (Affine.unipotentHom χ) k)`.
- `modelPoint_comp_unipotentHom` and `modelPoint_unipotentLieEquiv`: in the
  model, the vector of \(\mathfrak u\) with linear coordinates \(v\) is the
  point of \(U_{\mathrm{model}}(k[\varepsilon])\) given by the Lie kernel point
  with coordinates \(v\).
- `coord_lieKernelPoint`: the \(y\)-coordinates of that point are
  \(\varepsilon v_j\) (`coord_one_y`, homogeneity of positive weight).

These are the facts used by
[`Endoscopy.Weighted.UnipotentRationalDisplacement`](../../Endoscopy/Weighted/UnipotentRationalDisplacement.md)
to compute the map \(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\) in coordinates.
