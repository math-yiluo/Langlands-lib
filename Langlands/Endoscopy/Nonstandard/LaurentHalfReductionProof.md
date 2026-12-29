# Orbital integral comparison for a pinned Laurent family

`laurentHalfReduction` proves `LaurentHalfReductionStatement`. Assume the
geometric assertions `LaurentPinnedStatement` and `LaurentCameralStatement`.

1. Use the pinned assertion at the full subset to choose the family and
   its two Lie schemes. Changing the measures leaves all fields of an
   ordinary chart unchanged. `originalChart` copies these fields back to
   the family with its original measures. This gives the integral section,
   its regular generic parameter and the pinned description for any
   allowed stabilizer identification and finiteness proof.
2. Apply `StableLieFamily.toralChart` to the chart of the family with
   the new measures. The cameral assertion now produces the actual torus,
   the lattice chart and the isomorphism with its character identity.
3. Specialize `StableLieFamily.Uses` to the full row. In `compare_section`,
   substitute the equality of Levi and ambient groups and identify the
   tangent map of the identity with the identity. Apply `localOrbitSection`
   with the original integral model and Lie schemes, the chart's centralizer
   map, and the isomorphism to the cameral torus. This gives a finite set
   of rational classes, a section stabilizer identification and a transported
   Haar measure. The given torus identifications and induced quotient
   measures yield equality of the ordinary class sum and the section integral.
4. Use this very identification and finiteness proof in the pinned
   assertion. Substitute the integral equality into `fullLeviUnitSum` for
   the new measures. The half discriminant multiplies the entire integral.
