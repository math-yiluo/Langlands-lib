# The compact Cartan character in the mixed inducing line

For a theta-stable parabolic `Q`, write `compactNilradical` for the
intersection of the ambient nilradical with the complex compact algebra.
Its dimension is the degree `Q.degree` of standard induction. The compact
Levi preserves it and acts by `compactNilAction`.

`nilSumEquiv` adds vectors in the compact and noncompact parts of the
nilradical. Injectivity follows from the opposite signs of the Cartan
involution on the two summands. Surjectivity uses the two projections
$(1+θ)/2$ and $(1-θ)/2$, which preserve the nilradical because the
involution does. After transport back to the kernel of the Levi projection,
the full action is conjugate to the product of `compactNilAction` and
`transferAction`. Thus `det_nilAction` expresses its determinant as the
product of the compact determinant and `transferDeterminant`.

For `h : γ.HasThetaStableData Q P δ ν`, the ambient inclusion identifies
the maximal compact of the zero Levi of `P` with the compact Cartan of `γ`.
Indeed the zero Levi is already compact by minimality, and its image is
specified in `HasThetaStableData`. This gives `compactCartanEquiv` as a
group isomorphism. The compact character condition gives
`compactCharacter_eq`, which identifies `δ` times `transferDeterminant`
with the original compact character. Substituting into the product formula
gives `mixedCharacter_eq`. The character on the mixed line is the original
compact Cartan character times the determinant on the compact nilradical.
