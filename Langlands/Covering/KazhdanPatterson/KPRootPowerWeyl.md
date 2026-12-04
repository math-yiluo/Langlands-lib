# Weyl transport of genuine root power characters

Let the diagonal restriction of the supplied central cocycle on
\(\mathrm{GL}_r(F)\) be the parameter-\(c\) torus pairing for a
bimultiplicative symbol \(H\). The coefficient group is commutative
and killed by \(n\). Fix a covered-torus central character \(\omega\)
and a lift of the permutation matrix of \(w\). The homomorphism
`kpDiagonalWeylPullback w` sends a diagonal tuple \(t\) to
\((t_{w(i)})_i\). For positions \(i,j\),
`kpRootPowerCharacter_weylTwist` identifies the root power
character of the Weyl pullback at \((i,j)\) with the original root power
character at \((w^{-1}i,w^{-1}j)\). `kpRootPowerCharacter_swap` identifies
the character at the opposite coroot with the inverse character.

On a single diagonal position the cocycle on two inputs \(x,y\)
is \(H(x,y)^c\), independently of the position. The strictly ordered
diagonal pairs contribute one, and the determinant term gives this
value. Raising the section at \(x\) to the \(n\)-th power therefore
gives the section at \(x^n\) times the central coefficient
\(H(x,x)^{c\binom n2}\). The exponent counts the factors accumulated
one at a time in the cocycle multiplication.

Conjugating by the inverse Weyl lift carries the single-position
matrix to the inverse-permuted position. The conjugated lift and the
section over that new matrix have equal \(n\)-th powers, since the
kernel is central and killed by \(n\). Their cocycle coefficient is
fixed by conjugation and cancels. Multiplying the single-position
identities gives `kpTorusPowerSection_weyl` on all tuples. Applying
this identity on a coroot and evaluating against \(\omega\) gives
the comparison of characters. Inverting the coroot gives the
opposite-root formula.

Along consecutive positions the diagonal coroots multiply, with the
middle coordinate cancelling. `kpRootPowerCharacter_mul` transports
this identity through the power section. For an exceptional character,
the simple factors each equal the residue-normalized absolute value.
Induction on the gap between the positions and the inversion formula
then give the absolute value raised to the signed difference of the
positions in `kpRootPowerCharacter_exceptional`.

## Source

This argument uses the parameter-\(c\) diagonal product from
Kazhdan–Patterson, *Metaplectic forms*, §0.1, pp. 39–41 (PDF pp. 6–8),
and the Weyl pullback and root power characters in §I.1, p. 59 (PDF
p. 26), and §I.2, pp. 62 and 71 (PDF pp. 29 and 38).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
