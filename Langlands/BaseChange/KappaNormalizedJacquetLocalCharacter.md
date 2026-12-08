# The determinant-twisted Jacquet character relation with normalization

`kappaNormalizedJacquetLocalCharacter` proves
`KappaNormalizedJacquetLocalCharacterStatement` for a block parabolic of
\(\mathrm{GL}_n(F)\) over a nonarchimedean local field. For a continuous
determinant character, it compares given local twisted character values
of an admissible representation and its admissible normalized Jacquet
module, with a locally compact product Levi. The Levi element lies in the
determinant character kernel and admits arbitrarily small compact open
subgroups satisfying Iwahori contraction. The ambient local value is the
normalized Jacquet local value times \(\delta(m)^{1/2}\), for the open-kernel
positive character \(\delta\) used in normalization.

The determinant of each element of the unipotent radical is one, by the
block determinant formula. Hence the intertwiner descends to the actual
coinvariants. `kappaNormalizedJacquetEnd` uses the quotient equivalence to
express that map on the product Levi model of `normalizedJacquetOf`.
The endomorphism sends the class of \(v\) to the class of \(Av\), and its
scalar covariance holds for the entire product Levi.

Twisting the normalized representation by the positive half character
multiplies its local value by the half character at \(m\). The proof uses
the identity for character-weighted tests on an open neighborhood where
that character is constant. The representation equivalence preserves
the twisted distribution after conjugating the twisting operator.
Pushing the measure and the test functions through the Levi group
isomorphism then gives the local twisted character value on the block
diagonal subgroup. The unnormalized comparison
`kappaJacquetLocalCharacter` gives the asserted equality.

This is the determinant-weighted form of the Casselman comparison and
modulus conversion used in Clozel, *The fundamental lemma for stable
base change*, §2.1, proof of Proposition 2.1, pp. 261–262, with the
covariance convention of Henniart–Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)*, §3.9, p. 143.
