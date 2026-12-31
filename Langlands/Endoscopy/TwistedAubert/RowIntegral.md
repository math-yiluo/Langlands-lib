# The orbit integral for a whole cell

This is a measure comparison for the whole cells in the geometric lemma argument of AGIKMS §4.3, pp. 84–86 (proof of Lemma 4.1.4). It uses the sorting permutation of a row assignment and the compatible measures in its orbit data.

`RowAssignment.orbitProjection` maps the nested coinvariants into the original source Levi representation. It composes the normalized transport of the nested coefficient with the full refined Jacquet equivalence. Since the cell leaves each source block whole, `orbitProjection_mk` recovers the original vector on quotient representatives.

`orbitValue_integral` fixes an additive Haar measure on the field. There is a single nonzero complex scalar, uniform in the smooth representation, compactly supported orbit section and compact target Levi element. Integrating the section on `kernelPoint` times the lifted Levi element against product measure in the inversion coordinates gives this scalar times `orbitValue` in the sense of smooth weak integrals.

By `quotient_eq`, the quotient measure is a positive multiple of the pushforward of product measure. Its reciprocal supplies the scalar. The proof applies the linear projection to the simple function on the quotient and pulls the integral back along `quotientPoint` after testing by smooth linear forms. The half modulus equals one on the compact Levi subgroup, and `orbitProjection_mk` identifies the pulled back integrand with evaluation of the section.
