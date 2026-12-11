# Product coordinates on the Levi slice

The Levi slice \(L=MA\cap{}^0G\) has coordinates \(M\times A_0\), where \(A_0\) is the
subgroup of the additive split Lie algebra consisting of \(H\) with \(\exp H\in{}^0G\).
`splitPartSlice` uses multiplicative notation for this subgroup. It is closed by continuity of
the exponential and closedness of the zero group. It inherits local compactness and second
countability from the finite-dimensional split Lie algebra.

The equivalence `leviSliceCoordinates` sends \((m,H)\) to \(m\exp H\).
Its inverse restricts the Langlands coordinates `zeroLeviPart` and `splitCoord` of
`ParabolicLanglands`. For \(z=m\exp H\in L\), the inclusion \(M\subseteq{}^0G\) gives
\(\exp H=m^{-1}z\in{}^0G\). Centrality of the split exponential gives multiplicativity.

`leviSliceProductMeasure` transports a measure on \({}^0M\) to \(M\) using
`zeroLeviZeroGroupEquiv`, takes its product with a measure on \(A_0\), and pushes forward
to \(L\). The coordinate map from \({}^0M\times A_0\) is measure preserving for this measure
when the \(A_0\)-measure is s-finite. For left Haar measures on the two factors, the product
and its transport along the topological group equivalence give left Haar measure on \(L\).
