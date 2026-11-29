# The torus restriction of the Bruhat factor cocycle

`MonomialLiftData.CorootSymbolRelations` records the diagonal and
off-diagonal relations for the original simple coroot lifts after mapping
the kernel to the coefficient group. The diagonal multiplicative defect
is \(b(x,y)\). The commutator for increasing neighboring indices is
\(b(x,y)^{-1}\), and the commutator for separated indices is one.

The pushout homomorphism carries each original lift and kernel element
to the corresponding coordinates. The correction \(b(x,x)\) in the
coroot lift is a character of \(x\) by bilinearity and skew-symmetry.
It therefore preserves the relations. The descending product theorem
gives the multiplication factor of the corrected torus section.

On a diagonal matrix the Bruhat section evaluates to the monomial lift
with identity Weyl component. Evaluating the pushout coordinates of the
product of two such section values gives the cocycle value in simple
coroot coordinates. `BruhatLiftData.twistedSectionCocycle_diagonal`
then substitutes the prefix coordinates and adds the determinant twist.
With \(b=H^{-1}\) and twist exponent \(c+1\) it gives
`torusPairing H c`. The central surjection, its kernel map, and the simple
coroot relations are inputs.

The relations are those of Banks, Levy and Sepanski, *Block-compatible
metaplectic cocycles*, §1, Lemma 2, printed p. 135 (PDF p. 5), in type A.
The correction is in §2, printed p. 140 (PDF p. 10), and the diagonal
cocycle is §3, Lemma 1, pp. 146–147 (PDF pp. 16–17). For the exponent
convention see Kazhdan and Patterson, *Metaplectic forms*, §0.1,
printed pp. 39, 41 and 43 (PDF pp. 6, 8 and 10).
[Banks–Levy–Sepanski](https://doi.org/10.1515/crll.1999.507.131),
[Kazhdan–Patterson](https://doi.org/10.1007/BF02698770)
