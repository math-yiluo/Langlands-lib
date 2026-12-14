# Archimedean integration on the covering automorphic quotient

`KPTraceCoverData.pureArchAction` restricts bounded right translation on the full covering Hilbert space to the subgroup whose linear projection has trivial finite component. Its orbits are continuous by restriction from `continuous_kpL2RightAction_orbit` for a finite invariant quotient measure. The archimedean subgroup is second countable by `kpPureArchimedeanCover`. This gives almost everywhere strong measurability for any Borel measure on that subgroup.

For an integrable scalar kernel and the indicated measure, `genuineArchKernel` integrates this isometric action, giving a bounded operator on the full space. The name refers to its use for the covering trace. Projection to genuine vectors is a separate operation.

`finite_commute_pureArch` identifies the linear projection of a pure archimedean element using `ofInfinite_kpPureArchimedeanProjection`. The local commutant criterion then gives commutation with the image of the whole local cover at each finite place, including the image expressed in twisted coordinates. Passing to bounded right translations and applying `integratedIsometricAction_comm` gives `genuineArchKernel_comm`. No smoothness or trace-class estimate is needed for this commutation.
