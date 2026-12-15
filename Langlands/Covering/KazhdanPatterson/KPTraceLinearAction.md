# Canonical action in determinant norm coordinates

`kpTraceLinearAction` restricts the canonical automorphic right action to the determinant norm one group of rank $r+1$, using `adelicHomeomorph` to change models. Its orbits are continuous and each group element preserves the norm by the corresponding properties of the canonical action.

The split formula follows by writing an adelic element as a positive scalar times a norm one matrix with `kpTraceNormSplit`. The scalar belongs to the split centre by `mem_splitCentre_iff`, so `canonicalL2RightAction_of_central` removes it from the action.

`kpTraceLinearCoordinate` transports a matrix at a finite place along the inverse completion comparison. Its single-place insertion agrees with the adelic image of `kpLinearPlaceMap` by evaluating both at every place. Continuity of that adelic image follows from continuity of the group scheme insertion and `FiniteAdelicGL.localGL_topology_eq` for the spherical topology. These identifications relate finite Hecke actions to translations of adelic test functions.
