# Extending a prescribed z-extension to K-families

`Realization.AuxiliaryFamily.existence` proves
`Realization.AuxiliaryFamily.ExistenceStatement` by constructing a K-family
for the source of the z-extension and taking its central quotient. This is
the geometric part of the auxiliary data in Arthur, *A stable trace formula I*,
§4, p. 58, using central quotients of K-groups as on p. 56.

`IsInducedTorus.baseChange` writes an induced torus as the Weil restriction
of the multiplicative group for a finite product of finite separable fields.
After extension of scalars the coefficient algebra is still finite étale,
so the new Weil restriction is induced. This permits the actual base changes
of the kernel to be used as the local tori.

`ofComponent` starts with a K-family upstairs and the given kernel map on
one component. `CentralTorus.ofComponent` transports the map through the
frame. The same construction on each localization agrees with the transported
map by `CentralTorus.localizes_atLocalization`. Taking the quotient by this
global central torus gives the lower family and the extension between the
families. Uniqueness of the fppf quotient identifies the chosen component
downstairs with the prescribed target. Under this identification both the
projection and the kernel map agree with the original ones. Thus the entire
z-extension on the chosen component is equal to the given z-extension.

The quotient family uses the same closure maps and takes the images of
the integral subgroups as its integral subgroups. At each place where
source and kernel are unramified the upper family supplies its hyperspecial
subgroup and the local kernel is the base change considered above.
`existence_of_source` applies the K-group existence theorem to the source of
the z-extension with the closure maps of the ambient setting. This gives
the upper family with the specified component, simply connected derived
groups and local levels, to which `ofComponent` applies.
`existence` supplies `globalKGroupExistence`, which uses density of local
algebraic points and reductive models for unramified groups.
