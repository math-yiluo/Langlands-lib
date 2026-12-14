# Haar transport by an ambient conjugator

`AmbientConjugator.Induces` specifies the effect of a map on the two coordinates of centralizer points. The unit undergoes extension of scalars and conjugation by the ambient unit. The multiplier undergoes extension of scalars alone. This is an internal comparison for the associated centralizer measures in stable base change (Kottwitz 1986, §4 and Clozel 1990, §6.1).

The Cayley relation can be read from its two equations. The multiplier equation makes the Cayley scalar nonzero. The unit equation then exhibits a left inverse for the denominator, which is invertible in the finite-dimensional algebra. The two equations are preserved and reflected by the injective maps on scalars and algebra elements. This proves `cayley_iff`. Linearity of the tangent map yields `preimage_box` with the same integral coefficients.

`exists_reference` rescales a bi-invariant Haar measure by the ratio of the prescribed tangent scale to the coefficient in the eventual Cayley volume formula. For `map_measure`, the geometric determinant-one comparison descends to a determinant-one change of the reference basis. On sufficiently small boxes this change leaves the volume invariant. The preimage formula therefore gives equality of volumes on a box of positive finite measure, which determines the Haar measure under the continuous group isomorphism.
