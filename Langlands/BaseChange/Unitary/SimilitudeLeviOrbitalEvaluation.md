# Simultaneous orbital evaluation

`OrbitalMeasuresAt.Evaluates` requires one pair of compatible orbital measures for a family of tests. It specifies the image of the centralizer measure in the ambient group, integrability of each orbit function and the values of the orbital integrals. This packages the common normalization used by `exists_baseLeadingOrbit` and `exists_upperLeadingOrbit`.

`evaluates_pi` combines such evaluations for a finite product with componentwise twist and continuous tests. Each factor normalization is given by the image of a measure under a measurable map. The normalization on the product is the image of the product measure under the product of those maps. Indeed `OrbitalMeasuresAt.exists_pi` gives the product of the embedded centralizer measures. Each embedded measure is sigma-finite by closedness of the twisted centralizer and second countability. This permits `Measure.pi_map_pi` to identify the two descriptions. The same orbital product lemma gives integrability and the product formula for the values.

`evaluates_level_pi` specializes this to products of `levelDoubleCoset` indicators, using their continuity.
