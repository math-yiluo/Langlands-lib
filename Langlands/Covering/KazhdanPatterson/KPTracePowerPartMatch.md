# Central matching on the determinant-power part

Fix a finite trace place $p$ of covering degree $n$. Define `powerPart` of a covering test by restricting to the clopen subgroup where the projected determinant is an $n$-th power, extending by zero. The condition `OrbitalPair` on $(f,\tilde f)$ asks for star orbital matching of $f$ with the sum of coefficient translates of $\tilde f$ weighted by the faithful coefficient character. `MatchesWith` requires central-average matching at a specified covering central measure for every linear character with open kernel and every compatible genuine central character.

`PowerPartMatchStatement` says that if the covering central Haar measure satisfies `CoefficientMeasure` for the given linear central Haar measure, any `OrbitalPair` gives `MatchesWith` after replacing $\tilde f$ by its `powerPart`.

## Proof

The star image has determinant class one, as do its conjugates and their coefficient translates. Thus `orbitalPair_powerPart` preserves the raw identity. `star_orbitalPair` also supplies this identity for star pullback tests by the pointwise matching criterion.

`matching_of_restriction` applies the star orbital averaging theorem to the coefficient sum, expressed as a multiple of the anti-genuine projection. In the average along the covering centre at a star image, the support condition forces the central translating element to have determinant class one. The central scalar criterion places it in the image of the coefficient and scalar-power map. The integrand is continuous with compact support by compatibility of the characters and closedness of the centre. Restricting the specified measure to that image turns its integral into a coefficient sum and an integral over field units. The scalar identity for the twisted star map, together with genuineness and compatibility, identifies this with the linear central average. This gives `powerPartMatch` for the stated normalization.
