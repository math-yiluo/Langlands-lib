# The ordinary comparison from opposite induction

`OrdinaryInductionStatement` gives an internal reduction of the ordinary case of the reflection comparison in AGIKMS §6.5. Its first assertion builds an `AubertModel.Ordinary` for a given model. Its second assertion takes finite-length representations of the whole group and constructs a model with descent and an ordinary comparison, assuming that the tempered operator is bijective and the Aubert functor is additive, complex linear and faithful. The opposite induction functor is additive and complex linear in this assertion.

The input `OrdinaryInduction.Coefficients` identifies the two tempered spaces with inductions of `X` and `Y`. It includes an isomorphism from induction followed by duality to Levi duality followed by opposite induction. The two Levi extensions are `f` and `f'`. The dual of `Y` is identified with an irreducible representation of at most countable complex dimension.

`Regular` requires both endomorphisms to be nonzero. It removes the induced extensions from them and requires a `Deformation` comparing the dual of the resulting tempered map with the resulting co-tempered map. The natural isomorphism supplies the comparison for the induced extension. The analytic deformation and the functorial duality data are hypotheses here.
