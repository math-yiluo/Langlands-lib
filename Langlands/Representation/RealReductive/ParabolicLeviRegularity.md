# Ambient regular elements in a Levi subgroup

`ParabolicPair.ae_isRegular_leviSlice` gives full Haar measure to the ambient
regular locus in the Levi slice \(L\cap{}^0G\) when the ambient real reductive
group has connected real points in the sense of `IsConnectedRealPoints`.

`ParabolicPair.leviLieProjection` is the projection onto the middle summand
in the Levi and nilradical decomposition of the Lie algebra.
Multiplication by a sufficiently large power of the split exponential gives a
point \(w\) in the same connected component of \(L\) at which both transverse
blocks of \(\operatorname{Ad}(w^{-1})-1\) are invertible. The conjugation map in
exponential coordinates has these two blocks on the nilradicals and the
identity on the Levi Lie algebra at the origin. Its image therefore contains
an open neighborhood of \(w\). This neighborhood meets the ambient regular
locus, which is dense by analytic Haar nullity for the Weyl discriminant
numerator. Conjugation invariance gives a regular element in the original Levi
component.

The central split factor in `splitComponentProduct` lies in the Levi and acts
trivially in the adjoint representation. Projecting away that factor gives a
regular element in every connected component of \(L\cap{}^0G\). Applying
`IsExpLieAlgebra.ae_ne_zero_of_analytic` to the discriminant numerator on the
closed linear image of this slice proves the measure statement.
