# Local word systems with bounded letters

`IsKPTameWordSystem` packages the two local properties used in isolating spectral parameters by moments. Each word gives a supported replacement of the reference test on every genuine discrete summand. For each letter there is a bound independent of the summand on the part with lifted support. The bound can depend on the letter and place.

`KPTraceCoverData.tameWordSystem` supplies these properties for the normalized tame power tests at a finite place, acting by convolution on a left level invariant factor. The scalar family comes from `tameParameter`. The replacement property is `tameWord_supported`. For the bound, take the integral of the norm of the corresponding standard test against the chosen Haar measure. Lifted support supplies a model with a fixed line by `hasTameLine_of_liftedSupport`. The estimate in `kpIsotypicCharacter_word` then applies to the model. This construction is internal to the trace comparison.
