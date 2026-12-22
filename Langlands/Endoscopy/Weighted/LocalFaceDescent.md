# Local descent for a face of the height polytope

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, §16.1 and Lemma 16.14, uses normalized orbital
integrals in the splitting over Levi subgroups. This module derives the
single-place comparison for a rational face given by a cocharacter of
the reference torus. The cocharacter must vanish on the initial Levi
roots. The local model is integral in the sense of `LocalLevi.Integral`.

`LocalLieFamily.faceLeviValue` is the weighted class sum on the dynamic
Levi, with the Lie lattice and group unit of `faceRow` and the quotient
measures `faceMeasures`. It retains the coefficient of every original
class. In particular the coefficient may be complex.

`faceIntegral_eq_faceLeviValue` identifies this sum with the ambient
integral of the projected face weight. On a coset representative, take
an Iwasawa factorization into Levi, radical and integral parts. The
extended vertices agree with the normalized Levi vertices on the first
factor. Their volume equals the face weight there by `faceRow_weight`,
and the other two factors have no effect by `faceWeight_factor`.
`RationalLie.integral_measureAt` transports a quotient measure along
the equality of representatives and takes out the coefficient and the
ambient discriminant. `CellRow.Comparison.term_toral` then gives the
Levi term with its own discriminant. Summing and using
`localBlock_faceValue` gives `localBlock_faceLeviValue`.

For a Levi direction system and an invariant frame,
`descends_iff_faceLeviValue` characterizes `LeviRootRow.Descends` for
the top row. For every integral direction as above, the Levi sum must
agree with the prescribed value at its zero roots. Indeed, these
directions describe all faces, and the central space of a face
determines its Levi by injectivity of `fixedSpaces`. This criterion
keeps the identification with the prescribed row as an explicit
condition, including agreement for different faces of the same Levi.
