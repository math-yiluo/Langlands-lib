# Fixed points of the two orbit maps

`SameStabilizer.eq_iff` compares the images under \(g\) and \(h\) by
testing \(h^{-1}g\) on the original pair. Equality of the images is
equivalent to membership in the common stabilizer.

For group points, a fixed point has every affine coordinate in the
image of \(f\), so `CocharacterDatum.exists_affineMap_eq` gives a
preimage. Conversely, each coefficient endomorphism fixes \(f\) under
composition. For Lie vectors `Lie.finiteCoordinates` reduces both
directions to the fixed ring hypothesis on each coordinate.

For the endomorphism \(\sigma_i\), choose \(h\) taking the original
pair to its image under \(\sigma_i\). By naturality, applying \(\sigma_i\)
after conjugation by \(g\) amounts to using the conjugator
\(\sigma_i(g)h\). The first comparison, applied to this conjugator and
\(g\), equates the two fixed point conditions for every \(i\).
`jointDescent` then applies the coordinate criteria.
