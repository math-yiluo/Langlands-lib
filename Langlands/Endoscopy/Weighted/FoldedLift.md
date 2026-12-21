# Pinned lifts for an adjacent pair

Kottwitz and Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, Appendix A, pp. 17–18, compute the correction when
folding the two simple roots of \(\mathrm{SL}_3\). `first` and `second`
use the two consecutive diagonal blocks to lift the simple reflections.
`longest_val` and `braid` compute their alternating products of length three.

Over a field of characteristic zero, `pinned` implements the homomorphism
\(\mathrm{Ad}'\) of the appendix. Entrywise expansions give multiplicativity
and show that the determinant of the matrix formula is the cube of the
input determinant. On the upper root group the entries just above the
diagonal both equal the parameter \(x\), and the remaining upper entry
is \(x^2/2\). This records the choice of pinning.

Write \(h=\operatorname{diag}(2,1,1/2)\), the highest coroot at two.
Multiplying the image of the rank one reflection on the left by \(h\)
gives the matrix of the longest element's pinned lift. Thus `reflection_eq`
puts the correction \(h^{-1}\) on the left of the ambient lift. This
calculation only uses the explicit homomorphism and requires no
identification of its image with the fixed subgroup.
