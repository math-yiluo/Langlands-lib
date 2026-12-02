# Complex points and the represented Harris CM moduli problem

`cmHarrisComplexEmbedding` extends the Harris CM-type embedding at the distinguished
real place by `IsAlgClosed.lift`. The algebra-map law for the resulting algebra
homomorphism gives the required restriction.

For any embedding `φ : AlgebraicClosure F →+* ℂ`, `cmHarrisComplexTest` is
`Spec ℂ` with structure map given by the restriction of `φ` to `F`.
`cmHarrisComplexPointsOverHomeomorph` identifies the complex points of the
geometric level over `AlgebraicClosure F` with those of the original level
over `F`. It uses the inverse of `ringPointBaseChangeEquiv` for the scalar
tower `F → AlgebraicClosure F → ℂ`. Continuity in both directions follows
from the continuity and openness of the base-change map. Its compatibility
with level maps follows from naturality of the pullback-adjunction bijection.

`cmHarrisComplexModuliEquiv` next evaluates the representing isomorphism at
`cmHarrisComplexTest`, obtaining the set of normalized CM moduli classes.
`cmHarrisComplexModuliEquiv_map` applies
`representedCMBaseTower_map_classes` to identify every transporter map with
its action on the moduli classes.

These constructions derive the moduli interpretation of the actual complex
points from `CMRepresentabilityStatement` and the Library's topological base
change. Harris and Taylor begin their description of complex points by
choosing the complex embedding and evaluating the moduli problem over it in
§III.1, printed p. 91 (PDF p. 99). Literature ID
`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
