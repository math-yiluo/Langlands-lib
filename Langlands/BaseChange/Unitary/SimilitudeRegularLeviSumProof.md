# Regular Levi stable-sum descent from measure inputs

`similitudeRegularLeviSumDescentOfInputs` proves `SimilitudeRegularLeviSumDescent E` from `SimilitudeRegularFibreNormalization E` and `UnramifiedSimilitudeStandardLeviHaarUnimodular E`.

The proof starts with finite ambient families from `unramifiedSimilitudeRegularClassDescription`. The rational class comparison gives one Levi lift of each ambient representative. Its injectivity proves distinctness of the lifts and its surjectivity proves that the embedded lifts still cover the ambient classes. The Levi families and the new ambient families use the same finite index sets. The supplied reference Haar measure and the geometric conjugators of both fibres give a choice package to which fibre normalization applies.

At every point of the Levi fibres, `HasRegularOrbitalDescent` identifies the ambient centralizer with the image of the Levi centralizer. The resulting topological group isomorphism pulls the ambient centralizer measure back to the Levi. The two-sidedness of the Levi Haar measure and closedness of the centralizer allow `compatibleMeasureExists` to produce the Levi quotient measure. Restricting the two measure families to a singleton then gives matching centralizer measure images in the ambient group and lets the pointwise descent equalities apply.

The normalized constant terms in the norm pair and in the pointwise identities have equal values, so their Schwartz–Bruhat functions agree. Block-diagonal conjugacy in the ordinary Levi fibre preserves the relative discriminant. The twisted pointwise formula uses the discriminant of the base element throughout. The proof sums the integrable orbital integrals over the shared finite index sets and factors out the same inverse square root on both sides.

This is the stable-sum use of the normalized orbital descent in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), Lemma 2.12, pp. 267–268, and Haines, *The base change fundamental lemma for central elements in parahoric Hecke algebras*, arXiv:0808.3426v3, §§4.1–4.4, pp. 20–24.
