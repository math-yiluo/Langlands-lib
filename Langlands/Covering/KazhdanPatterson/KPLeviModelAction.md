# Standard Hecke operators on fixed sections of a covered Levi model

`IsKPLeviFixedSection D hn B ρ f` specializes `IsFixedSection` to the covered standard parabolic of shape `B`, the trivial radical character and the level lifted by `D`. Thus `f` transforms on the left by normalized parabolic covariance for `ρ` and is invariant on the right by the lifted level.

Suppose the coefficient space is a nonzero submodule `Z` of an inner product space and `ρ` restricts a unitary action on the ambient space. Suppose also that `Y` is a genuine admissible irreducible Levi model whose intertwining images in `Z` have dense span. Under the normalized integral splitting hypothesis, if the normalized induction of `Y` has a one-dimensional fixed space, `IsKPLeviFixedSection.letters` computes the convolution on the sections with values in `Z`. Against any linear functional, the standard test multiplies the evaluation by the corresponding `standardHeckeScalar` of the induced parameter. The adjoint multiplies it by the complex conjugate. The parameter and the convolution use the same Haar measure.

The argument combines three internal results.

* `HasUnitaryLocalModel.unitarizable` detects a nonzero intertwiner by testing against a nonzero vector of `Z`. Irreducibility gives injectivity, so pulling the ambient form back gives a positive invariant form on the model.
* `HasUnitaryLocalModel.separating` applies `DenseLocalImages.compress` to the inclusion of the smooth vectors and the identity group homomorphism. Each nonzero smooth vector survives a map to the model.
* `kpNormalizedInductionPositiveForm` supplies the form on induction. Triviality of the cover modular character gives inversion invariance of Haar measure. Now `kpCoverStandardParameter_letters` computes both actions on the model. The lifted Iwasawa decomposition and separation allow `IsFixedSection.integral` to transfer these actions to the given section.
