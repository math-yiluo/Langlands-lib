# Isolating rational fibres at one finite place

`SimilitudeIsolatesRationalFibre` expresses a uniform support conclusion for a local component. For every tensor with that component and the given adelic support bound, a nonzero central average along the orbit of a rational point forces membership in the specified adelic fibre. This is the rational separation step in the localization argument modeled on Clozel, Duke Math. J. 61 (1990), p. 295.

`exists_similitudeOrdinaryIsolationList` and `exists_similitudeTwistedIsolationList` apply `exists_similitudeFiniteOrbitList` to the identity and the automorphism of the norm-one group respectively. In the twisted case the compatibility with the chosen local projection is `atPlace_map`. The period condition ensures that twisted conjugation preserves the stable norm condition. Ordinary conjugation preserves the stable class because a conjugator extends to the algebraic closure.

For a principal point, projection to the chosen finite place is extension of coefficients. The descent results of `SimilitudeStableConjugacyDescent` reflect the resulting relation to the number field and extend it to every completion. The lists depend on the bound and can be fixed before choosing the local test. These results assume a compact adelic bound and do not construct the tensor.
