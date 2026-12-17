# A common bound gives fine moduli

`moduli_of_bound` concerns a proper flat family $Y\to A$ over a locally Noetherian scheme. Suppose that an ideal $J$ and its square cut out finite relative effective Cartier divisors locally of finite presentation. Assume `AdmitsBound`, meaning that for every $S\to A$ every simultaneous normalization of $Y_S$ is `IsAdmissible` for $J_S$. This means it is a bounded map with denominator $J_S$ and a numerator ideal cutting out a flat locally finitely presented closed subscheme over $S$.

Under these hypotheses the theorem gives a separated, quasi-compact, locally finite type morphism to $A$ with a universal simultaneous normalization in the sense of `NormalizationFamily.IsUniversal`.

The construction uses `exists_smoothParameter`. The universal numerator ideal has finite blowup over the ambient family by local Noetherianity. Its smoothness over the parameter and the relative Cartier condition give a simultaneous normalization by `IsBoundedMap.simultaneous`.

For `SmoothParameter.universal`, the pullback pasting and cancellation rules identify a cartesian comparison over a given parameter map with a pullback square over the induced map of ambient families. Pulling back the bounded map preserves boundedness by flatness of the two closed subschemes. Properness and smoothness also pull back, so the construction gives an object over every test mapping to the parameter.

Conversely, the assumed bound presents a test object by a numerator ideal. The blowup of this ideal is smooth because the given bounded map realizes it up to isomorphism. The smooth parameter classifies this ideal by a unique base map. Equality with the pulled-back numerator gives a unique cartesian comparison by `IsBoundedMap.existsUnique_pullback_iff`. Any cartesian comparison must induce that equality by base change and recovery of the numerator from the bounded map. This proves uniqueness of the pair of maps.
