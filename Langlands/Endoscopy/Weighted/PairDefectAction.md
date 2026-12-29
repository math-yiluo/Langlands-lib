# The normalizer action of a diagonalization defect

The exceptional pair in Halleck-Dubé, Lemma 16.21, pp. 159–160,
requires knowing whether Galois exchanges two root groups. This module
derives the corresponding action on the roots from `ToralDiagonal`
and the valuation criterion of `SingleRootDefect`.

Fix a regular diagonalization with toral parameter $Z$ and diagonalizer
$m$ over the separable closure. Let $c$ identify the rational centralizer
torus with the pinned torus after base change. For one Galois element
$\sigma$, `GeometricLie.ConjugatesTori.defect` computes conjugation by
$m\sigma(m)^{-1}$. The proof descends the conjugator along the map of
spectra induced by $\sigma$, then inverts it and composes with $m$.
The resulting normalizer element induces an isomorphism $\tau$ of the
pinned torus. Transport of characters gives
$$
\sigma(c^*\chi)=c^*((\tau^{-1})^*(\sigma\chi)).
$$
The comparison of coefficient points with sections identifies the
descended conjugator with the actual point $\sigma(m)$.

`LocalLevi.DefectAction` records this normalizer, its Weyl element $w$
and compatibility of the corrected character action with $Z$.
`Diagonalizes.defectAction` constructs the data by applying the
normalizer calculation to the centralizer chart and using the chart's
Galois identity on tangent evaluations. In particular, `root_weight`
and `root_value` identify the transformed character and value of each
root. The root permutation is the pinned Galois action followed by $w$.

For an exceptional root $a$ with nonzero value $s$, `exceptional_image`
shows that the permutation fixes $a$ if $\sigma s=s$ and sends $a$ to
its opposite otherwise. Valuation invariance confines the image to the
exceptional pair. Opposite roots have opposite values, and invertibility
of the Weyl group order implies $2s\ne0$.
