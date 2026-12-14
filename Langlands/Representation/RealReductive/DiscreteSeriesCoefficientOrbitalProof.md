# Orbital integrals of discrete series coefficients

`discreteSeriesCoefficientOrbital` proves S13.3. The first two parts use
`integrable_orbit_normalizedInverseCoefficient` and
`elliptic_normalizedInverseCoefficient` with `discreteSeriesCoefficientDecay`.
The regular orbital bound comes from `invariantIntegralAnalyticInputs`.
`ellipticOrbitalWeight` gives the group integral bounds over compact subsets of
the elliptic regular set and continuity of the conjugation integral there.

For nonelliptic regular elements we adapt the argument of
`orbitalIntegralOn_normalizedInverseCoefficient_eq_zero`. The split scalar
character of the representation is continuous by evaluation on the unit vector.
`discreteSeriesInfinitesimalCharacterReduction` with `irreducibleAdmissibleCharacters`
then gives an infinitesimal character for this representation. Admissibility puts
its compact-finite vector in the Harish-Chandra module, where the infinitesimal
character implies finiteness under the enveloping algebra centre. The Selberg
principle `squareIntegrableCoefficientSelberg` thus applies to the square-integrable
coefficient. On the zero group, unitarity identifies the normalized inverse
coefficient with the complex conjugate of this coefficient multiplied by the
normalization constant. Both operations commute with the orbital integral,
so the vanishing carries over.

The semisimple estimates are Harish-Chandra, *Discrete series for semisimple
Lie groups II* (1966), Theorems 5–6, printed p. 32, and Lemma 26, printed
pp. 35–36. Theorem 11, printed p. 78, is the nonelliptic vanishing theorem.
