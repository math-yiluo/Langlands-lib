# Simple connectedness of a direct product over a field

`Langlands.GroupScheme.simplyConnectedTensor` proves `SimplyConnectedTensorStatement.{u}`
for two simply connected group schemes over an arbitrary field in universe `u`.
The product is semisimple by `DirectProduct.isSemisimple_tensor`.

Given an incoming central isogeny `q : C ⟶ H ⊗ K` with semisimple source, the proof lifts
the two product inclusions through `q` using `SimplyConnectedHomLift.liftHom`. The lifts
commute on every test scheme because their composites through `q` commute and the
kernel of `q` is finite. Multiplication of the lifts gives a group-scheme homomorphism
`s : H ⊗ K ⟶ C`. The two projections of `s ≫ q` are the product projections, so
`s ≫ q = 𝟙 (H ⊗ K)`. Both `q ≫ s` and `𝟙 C` have composite `q` with `q`. Cancellation
through the central isogeny on maps out of the connected reductive group `C` gives
`q ≫ s = 𝟙 C`, proving that `q` is an isomorphism.
