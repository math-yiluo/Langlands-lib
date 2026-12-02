# The diagram of finite étale base changes

Let `L / K` be separable algebraic and let `f : X ⟶ Spec K`. The finite
intermediate fields, ordered by inclusion, form a filtered poset.
`finiteLevelEtaleDiagram` sends a finite intermediate field `E`, in the
opposite poset, to the étale object `X_E ⟶ X`. It is étale because `E / K`
is finite and separable and étaleness is stable under base change. The
transition maps are base changes of the maps `Spec F ⟶ Spec E` for
`E ⊆ F`, so they are affine. If `f` is quasi-compact and quasi-separated,
then so are the schemes `X_E`, since `Spec K` is affine and the projections
to `X` are affine.

`finiteLevelSchemeCone` is the cone on the underlying scheme diagram with
point `X_L` and legs `levelMap f E`. The pullback square at each index
exhibits `X_L` as `Spec L ×_{Spec E} X_E`. The theorem
`FiniteIntermediateField.isLimitSpecCone` gives the limit `Spec L` of the
spectra of the finite intermediate fields. Base change of that limit along
the given cartesian squares gives `finiteLevelSchemeConeIsLimit` via
`isLimitOfIsPullbackOfIsConnected`.

These constructions supply the inverse system used in the degree-zero
application of SGA 4, Exposé VII, Corollaire 5.8 in `SectionsProof`.
