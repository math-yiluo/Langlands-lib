# Splitting over the inertia fixed field for products of tori

`inducedTorusProductUnramified` specializes
`groupUnramified_baseChanged_prod_of_isTorus` to the completion $K=F_v$
with its finite-place valuation. The local result works for any pair of
tori over a field $F$ embedded in a nonarchimedean local field $K$.
Inducedness enters only through `IsInducedTorus.isTorus`.

For the criterion, `RegularPrenormQuasiSplit.isQuasiSplit_of_isTorus`
supplies quasi-splitness over the local field. Over the inertia fixed field
`IsTorus.hasSplitMaximalTorus_iff` reduces the existence of a split maximal
torus to splitting of the group itself. In one direction the given maximal
torus inclusion is an isomorphism by `IsMaximalTorus.isIso_of_torus`.
In the other direction choose a maximal torus by `maximalTorusExistence`
and transport splitting along the same isomorphism.

Apply `groupUnramified_iff_of_isTorus` to each factor and to the product
over $K$. They are tori by `IsTorus.tensor` and `IsTorus.baseChange`.
The factors split over the inertia fixed field of $K$, so their product
splits there by `IsSplitTorus.tensor`. To identify this product with the
one in the conclusion, first extend `baseChangeTensorIso` for $K/F$
to the inertia fixed field. Then compose it with `baseChangeTensorIso`
for the extension of $K$ to that field.
