# Whittaker normalization on a product of tempered blocks

`signedBlockLines` proves `SignedBlockLinesStatement`. The argument follows the
normalization of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, §1.4, pp. 18–19: the operator on a standard
module is normalized by its Whittaker functional, and the operator on the
quotient is obtained by descent along the standard projection. The product
dimension is the Whittaker-line input of the heredity argument in Appendix D.2,
pp. 181–182. The proof uses irreducibility of the standard source at each
occurring label, which is a hypothesis of the statement.

## A single block in matrix coordinates

The private lemma `inCoordinates` shows that the two spaces of linear forms in
`TemperedGLCoordinates` are equal as sets of linear forms on the same vector
space. The subgroup equivalence $d$ and the character identity carry the
equivariance equation in both directions; surjectivity of $d$ gives the
converse. In matrix coordinates `RankinSelberg.analyticTemperedWhittakerType`
gives full Whittaker type for the irreducible analytically tempered
representation of $\mathrm{GL}_{m+1}(E)$ and the standard character, so the
space is isomorphic to $\mathbb{C}$ and has dimension one. This is the first
part of `TemperedGLCoordinates.line`. Its second part is involutivity of the
group automorphism: write an element as $e(y)$, use the compatibility of the
automorphism with `glTwist` twice, and apply `glTwist_glTwist`.

## Descended operators fix the block functionals

Let $q\colon I\to\pi$ be a standard projection (`TwistedGL.IsStandardProjection`)
from an irreducible source $I$. Since $q\neq 0$ and $I$ is irreducible, $q$ is
injective; surjectivity is part of the projection hypothesis, so $q$ is an
equivalence of representations. Precompose the normalized source functional
$\Omega$ of the `WhittakerTwist` with the inverse equivalence. The resulting
functional $\omega$ on $\pi$ is equivariant because the inverse intertwines,
and satisfies $\omega(qx)=\Omega(x)$; as $\Omega\neq 0$, also $\omega\neq 0$.
When the block space has dimension one, every functional there is $c\,\omega$.
For an operator $Y$ with `TwistedGL.IsArthurDescent`, the descent equation
$Y(qx)=q(T x)$ for the source operator $T$ and the normalization
$\Omega(Tx)=\Omega(x)$ give
$c\,\omega(Y(qx))=c\,\Omega(Tx)=c\,\Omega(x)=c\,\omega(qx)$, and surjectivity of
$q$ gives $c\,\omega\circ Y=c\,\omega$. This is the private lemma
`quotientFix`; `quotientFixDatum` restates it after replacing the source
datum by an equal pair of subgroup and character.

## Assembly

`ProperInduction.gl_smaller` gives the strict inequality between the degree of
each block and the degree of the ambient group for a presentation with
$0<t$, so the block hypotheses apply at every slot. The dimension one claims
follow from `TemperedGLCoordinates.line`. `GeneralLinear.exists_twists`
supplies a family of descended operators, indexed by labels, so repeated
slots carry the same projection and operator. For an arbitrary descent $Y$,
the first condition of `GeneralLinear.Descends` identifies $Y.\theta$ with the
given automorphisms, whose involutivity is the second part of
`TemperedGLCoordinates.line`; the second condition is the descent equation
used by `quotientFixDatum`, with the assumed equality of the source datum
and the block datum.

## The product line

The private lemma `productLine` treats the external tensor product. The
assumed elements of the subgroup lifting the coordinate axes are chosen by
`choose`; they form homomorphisms from each block subgroup into the subgroup,
since the inclusion of the subgroup is injective and `Pi.mulSingle` is
multiplicative. Apply the second part of `leviGenericMember` with a single
representation (index type `Unit`), the identity group equivalences, the
first slot $0$ distinguished and the residual representation there equal to
that block. Since every other block space has dimension one, this gives a
linear equivalence between the product functional space and the line of the
first block, which has dimension one.
