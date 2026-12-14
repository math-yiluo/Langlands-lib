# Regular approximation at a displayed finite place

`KPCharacterOrZero μ χ` means that the distribution $\chi$ is zero or is the character of an irreducible admissible representation for the given Haar measure. This accounts for the extension by zero when a coefficient has no chosen local model.

* `kpIsotypicCharacter_or_zero` uses the existence of an isotypic realization for a nonzero distribution and independence of that realization.
* `kpLinearLiftCharacter_or_zero` unpacks the lift selected for the cuspidal class when it exists. Irreducibility is part of the character lift condition.

For the twisted finite-place cocycle, assume the number-field kernel characters have the prescribed values on Steinberg defects. `KPCharacterOrZero.tendsto` gives convergence on regular cutoffs of each test. In the nonzero case the finite completion has characteristic zero and the kernel character has the required defect by `WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect`, so the local theorem `kpRegularTraceCutoff_character` applies.

`kpFinitePlace_regularReplacement` takes a family of these distributions with finite range. It applies `kpRegularInterpolation` to the range itself. The resulting regular anti-genuine test preserves all evaluations of the original anti-genuine test, including repeated occurrences of a distribution. Finiteness of the range is an explicit hypothesis.
