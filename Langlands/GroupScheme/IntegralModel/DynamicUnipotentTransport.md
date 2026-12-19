# Generic points of the dynamic unipotent subgroup as points of its integral model

The module `Langlands.GroupScheme.IntegralModel.DynamicUnipotentTransport`
specializes the transport \(\Theta_L\) = `M.modelTransport L` of
[`ModelPointTransport`](ModelPointTransport.md) to the dynamic unipotent
subgroup. Here \(\Theta_L\) identifies \(G(L)\), for a \(K\)-algebra \(L\),
with the points of the corepresented coordinate functor of an integral model
\(M\). The module shows that on points of the dynamic unipotent subgroup,
\(\Theta\) agrees with the coordinates of the integral model of that subgroup
from [`DynamicUnipotent`](DynamicUnipotent.md) and
[`DynamicUnipotentCoordinates`](DynamicUnipotentCoordinates.md). It proves
this for rational points (through `subgroupMulEquiv`) and for Lie algebra
vectors (through `unipotentLieEquiv`). So statements about the group law of
\(U_G(\lambda)(F)\) and about \(\mathfrak u\) can be checked on the
polynomial coordinates of the corepresented dynamic unipotent group of the
model.

## General base

\(R\) is a domain with fraction field \(K\), `M : IntegralModel R K G` has
smooth structure map (`[Smooth M.group.X.hom]`), and \(\chi\) is a
cocharacter of `M.group`. Let \(p\colon P\to G\) be a closed subgroup
(`hp`) whose image under the inverse generic isomorphism is the dynamic
unipotent subgroup of the base change of \(\chi\) (`hχ`). Then
`DynamicUnipotent.model M χ p hp hχ` is the integral model of \(P\) whose
group is the corepresented dynamic unipotent group
`Corepresented.UnipotentPrimitive.unipotentFunctor (Dynamic.Affine.cocharacter χ)`.

- `modelTransport_comp_unipotent`: for a \(K\)-algebra \(L\) and
  \(x\in P(L)\), \(\Theta_L(p\circ x)\) is the underlying point, in the
  coordinate functor of `M.group`, of the point of the corepresented
  dynamic unipotent group given by the model point of \(x\) for
  `DynamicUnipotent.model`. The proof uses the naturality of model points
  for the model morphism `DynamicUnipotent.inclusion`
  (`Hom.modelPointEquiv_comp`). The inclusion is the cut inclusion followed
  by `AffineCoordinates.groupSchemeIso`. On points it is the inclusion of
  the subfunctor (`Corepresented.groupSchemeMap_affinePoints`).

## Local fields

The section is stated for a field \(F\) with a valuation (`ValuativeRel F`)
and its valuation ring \(\mathcal O_F\) = `𝒪[F]`; in the application \(F\) is
a nonarchimedean local field. Let \(G\) be an affine group over \(F\),
`M : IntegralModel 𝒪[F] F G` with smooth structure map, \(\chi\) a
cocharacter of the model and \(\lambda\) = `M.genericCocharacter χ`.

- `DynamicUnipotent.modelTransport_subgroupMulEquiv_symm`: for
  \(t\in U_G(\lambda)(F)\) (`subgroupFunctorPoints`), the transport of the
  \(F\)-point \(t\) (`rationalCoeffEquiv`) is the underlying point of
  `(subgroupMulEquiv M χ).symm t`. Writing \(t\) as the image of a point of
  the model, this is `modelTransport_comp_unipotent` for the inclusion
  `Dynamic.Affine.unipotentHom λ`, together with
  `range_unipotentHom_genericCocharacter`.

Assume further `[IsAffineHom (Dynamic.Affine.unipotentScheme λ).X.hom]` and
polynomial coordinates \(y\colon\mathrm{Fin}\,n\to\) `coordAlgebra M χ`
with `hy : Function.Bijective (MvPolynomial.aeval y)`.

- `DynamicUnipotent.modelTransport_unipotentLieEquiv`: for
  \(v\in F^n\), the vector `unipotentLieEquiv M χ hy v` of \(\mathfrak u\)
  is a point of \(G\) over the dual numbers \(F[\varepsilon]\). Its
  transport is the underlying point of the Lie kernel point
  `Corepresented.lieKernelPoint` of the corepresented dynamic unipotent
  group with linear coordinates \(v\), namely
  `(modelLieCoordEquiv M χ hy F).symm v`. The proof unfolds
  `unipotentLieEquiv` through `lieSpaceEquiv` and `genericLieEquiv`, then
  applies `modelTransport_comp_unipotent` and
  `modelPointEquiv_genericLieEquiv`.
- `DynamicUnipotent.coord_lieKernelPoint`: if moreover each \(y_j\) is
  homogeneous of positive weight \(d_j\), then the \(y_j\)-coordinate of
  the Lie kernel point attached to \(X\) is
  \(\varepsilon\cdot\) (the \(j\)-th linear coordinate of \(X\)). The
  constant term is \(y_j(1) = 0\) (`Corepresented.fst_coord_lieKernelPoint`
  and `Corepresented.UnipotentPrimitive.coord_one_y`). The
  \(\varepsilon\)-term is the linear coordinate by definition of
  `modelLieCoordEquiv`.
