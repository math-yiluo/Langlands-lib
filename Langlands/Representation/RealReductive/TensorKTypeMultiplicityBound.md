# Compact-type multiplicity bounds for tensoring images

`HasKTypeMultiplicityBound.tensorFiniteDimensional` takes a bound \(C\dim\tau\) for the multiplicities of irreducible compact types \(\tau\) in a Hilbert action \(\pi\). For any finite-dimensional Hilbert action \(F\), it gives the bound \(C\dim F\dim\tau\) for \(F\otimes\pi\). The proof moves \(F\) to the source by its contragredient via `tensorIntertwinerEmbedding` and applies `intertwiners_bound_of_irreducible` to the resulting finite-dimensional source.

`HasKTypeMultiplicityBound.of_injectiveHarishChandraIntertwiner` passes a multiplicity bound to an admissible Hilbert action whose Harish-Chandra space injects equivariantly under the maximal compact subgroup into an action with that bound. The image of each finite-dimensional compact intertwiner lies in the compact-finite space. Admissibility makes those compact-finite vectors smooth, so the intertwiner factors through the source Harish-Chandra space and can be composed with the injection.

`IsAdmissibleHilbertTensoringImage.hasKTypeMultiplicityBound` combines the two bounds using `tensorHarishChandraEquiv`. With the inner-type and Haar-measure hypotheses in `globalCharacter`, `IsAdmissibleHilbertTensoringImage.hasGlobalCharacter` then gives the global distribution character of the admissible Hilbert model by taking the trace of the integrated action.
