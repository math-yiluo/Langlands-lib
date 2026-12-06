# Haar measure under the archimedean radical displacement

The change of variables in ordinary parabolic descent uses the displacement
\(u \mapsto m^{-1}u^{-1}mu\) for a Levi element \(m\). This is an internal
step for the descent used by Henniart and Herb, *Automorphic Induction for
GL(n) (over Local Nonarchimedean Fields)*, §7.7. The calculation uses upper
block coordinates and applies over a finite-dimensional, second-countable
normed field extension of \(\mathbb R\), including \(\mathbb R\) and
\(\mathbb C\). The field and the unipotent radical carry the Borel
\(\sigma\)-algebras of their respective topologies.

Write \(X_{ij}\), \(i<j\), for the upper blocks of \(u-1\).
`parabolicRadicalDisplacementLinearPart` acts on the \((i,j)\)-block by
\(X_{ij}\mapsto X_{ij}-m_i^{-1}X_{ij}m_j\). The formula for the inverse of
an upper unipotent matrix gives \((u^{-1})_{ij}+X_{ij}\) as a sum of products
of blocks of shorter distance. The proof uses induction on \(j-i\) for the
inverse blocks in this sum. The multiplication and conjugation formulas in
`BlockUnipotentCoordinates` then give the same dependence for the correction
to the linear part of the displacement.

`ArchimedeanRadicalDisplacementStatement` assumes additive Haar measures on
the rectangular blocks and a nonzero real determinant of the linear part.
The theorem `map_parabolicRadicalDisplacement_coordinateHaar` factors the
displacement through that linear map followed by a triangular translation.
The inverse linear map acts separately on each block, so composing the
correction with it retains dependence on blocks of strictly smaller distance.
`finiteTriangularTranslation` preserves the product measure. The real linear
change of variables scales it by the reciprocal absolute determinant.
Transport along the radical coordinate homeomorphism gives the stated
pushforward of the coordinate measure on the radical.
