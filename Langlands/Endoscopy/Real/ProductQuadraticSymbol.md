# The quadratic character of a discriminant

`quadraticSymbol K` is the bimultiplicative pairing

$$
 C_K\times K^\times\longrightarrow\mathbf C^\times,\qquad
 ([a],b)\longmapsto (a,b)_2
$$

on idèle classes and nonzero elements of a number field $K$. Its second
argument is inserted as a principal idèle. Fixing $b$ gives the continuous
Hecke character `quadraticCharacter b`, including when $b$ is a square.
This formulation lets the discriminants of different rows be multiplied
without first choosing embeddings of their quadratic fields into a common
extension.

## From Hilbert reciprocity to Artin action

The construction specializes `KTheory.ideleHilbertPairing` to $n=2$, using
$-1$ as primitive root. `QuadraticSymbol.sign` reads a square root of unity
in $K$ through a complex embedding. Its value is $1$ at the identity and
$-1$ elsewhere by `sign_apply`, hence independent of this choice.
`QuadraticSymbol.onIdeles` restricts the second argument to principal idèles.
The Hilbert reciprocity theorem `ideleHilbertPairing_principalIdele` makes
the pairing trivial when the first argument is also principal. Thus the
first variable descends to the quotient. `nyllIdeleClassEquiv` transports
that quotient to `Global.IdeleClasses K`.

For a finite abelian extension $E/K$ and $\beta^2=b$ in $E$,
`quadraticSymbol_artin` gives value $1$ exactly when the arithmetic Artin
symbol of the class fixes $\beta$, and $-1$ otherwise. Indeed,
`ideleHilbertPairing_principalIdele_eq_kummerCharacter` evaluates the
pairing on the inverse of the geometric Artin symbol. The normalization
identities in global class field theory identify this with
`arithmeticFiniteArtin`. The Kummer value becomes $\sigma(\beta)/\beta$
after applying $K\to E$, which is injective. Since $b$ is nonzero, this
quotient is one precisely when $\sigma(\beta)=\beta$.

For a one-place idèle, `quadraticSymbol_single` evaluates the local
Steinberg symbol on the local argument followed by the image of $b$.
The proof swaps the arguments to apply `ideleHilbertPairing_singlePlaceIdele`
and swaps back locally. `quadraticSymbol_finite` expresses this formula on
`finiteClassInclusion`, using `finitePlaceLocalArtinInput` to compare the two
completion models.

## Continuity, norm kernel and square classes

Values square to one, so a square $b$ gives the trivial character. For a
nonsquare take $E=K[\omega]$ with $\omega^2=b$ in `QuadraticAlgebra`.
The Artin description proves continuity by factorization through a finite
discrete Galois group. This yields `quadraticSymbol_continuous`.

In any quadratic extension containing a square root of a nonsquare $b$,
that root generates the extension. The lattice of intermediate fields has
only its two endpoints by primality of the degree, and the root cannot be
in $K$. Fixing it therefore forces an automorphism to be the identity.
`quadraticCharacter_normKernel` now follows from the Artin kernel formula
`arithmeticFiniteArtin_ker_ideleClassNorm`.

If the character of a nonsquare were trivial, Artin surjectivity for the
quadratic algebra above would make its Galois group a singleton, contradicting
its order two. Thus triviality detects squares (`quadraticCharacter_eq_one_iff`).
Bimultiplicativity applied to a ratio gives `quadraticCharacter_eq_iff`,
which identifies equality of characters with equality of square classes.
