# Local height segments at a transverse pair

`LocalLieFamily.rootLeviValue` is the weighted value in the smallest
invariant Levi containing the given root and the base Levi. For the
transverse root of `ToralPoint.Transverse` this Levi has relative rank
one. This definition isolates the remaining rank-one integral in the
local calculation of Halleck-Dubé, Lemma 16.22 and (16.4.4).

`differencesIn_of_face_unit` applies integral factorization to each
contributing coset. For every chamber, the height on the resulting
Levi element agrees with that of a refinement of the face. Projection
of the refined height onto the center of the face Levi gives the
intrinsic height there. Testing against every vector of this center
places all height differences in its orthogonal complement within the
base flat. This argument works on the same set of cosets for all the
test vectors.

For a transverse pair, choose a face with Levi `rootLevi i`. The
relative discriminant bound follows from `faceUnitRatio_of_transverse`.
Its relative space is the line of the projected coroot. Positivity and
`LeviBlock.segment_of_line` give `segment_of_transverse` with first
moment times projected coroot length equal to `rootLeviValue`.

Consequently `localLeviValue_of_transverse` gives the mass at the base,
`rootLeviValue` on relative lines containing the root, and zero
elsewhere. In particular `value_zero_of_transverse` applies in relative
rank greater than one. These results allow arbitrary class
coefficients. They do not evaluate the mass or the rank-one integral.
When all roots outside the base have order zero,
`unitRatio_of_unit_roots` supplies the hypothesis for constant heights.
