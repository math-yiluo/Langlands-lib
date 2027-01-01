# A uniform composition scalar on the compact picture

The theorem `gallery_numerators` treats admissible unitarizable inducing representations of finite length. It assumes that each of the three continued pairs can be formed for every such representation on its own fixed starting region. Write $N_{ij}$ and $d_{ij}$ for the polynomial numerators and denominators. Then at every unramified parameter,
$$
d_{02} N_{12} N_{01}=d_{01}d_{12} c N_{02}
$$
for one nonzero complex scalar $c$.

The first part of the proof adapts the comparison in `DynamicContinuedPairComposition` to retain the dependence on measures explicitly. Take the positive scalar $s$ of `exists_galleryIntegralOperator_comp_smul` before choosing any representation. Let $a_{ij}$ be the scales of the three quotient charts. These too are independent of the representation. On an irreducible admissible representation, intersect the three dense open regular regions with the generic open for the gallery of three vertices. On this nonempty open, the compact picture equivalences conjugate each continued operator to the represented integral operator multiplied by $a_{ij}$, by `continuedPairGalleryScale`. Conjugating the represented composition formula gives $c=a_{12}a_{01}s/a_{02}$.

If the displayed polynomial difference applied to a compact vector were nonzero, evaluation at some compact group element would give a nonzero coefficient. The separation argument of `IntertwiningInjective` gives an irreducible admissible projection detecting this coefficient. For each edge the projection commutes with the numerator up to the original denominator times the projected continued operator, on the projected regular region. This follows by cross multiplication on the common starting region and polynomial uniqueness. Thus the projected difference vanishes on the nonempty open obtained for that projection. It is polynomial, since polynomial operator families can be applied to polynomial vector families. Polynomial uniqueness makes it zero everywhere, contradicting detection of the coefficient. The open used here can vary with the projection.
