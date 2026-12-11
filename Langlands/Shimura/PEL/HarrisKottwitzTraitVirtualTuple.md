# Virtual tuples at Harris trait fixed points

Kottwitz describes PEL tuples with Frobenius in *Points on some Shimura
varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §10, p. 402.
In §16, p. 429, the tame correspondence identifies the first translated
level with the second translated level via a polarized prime-to-\(p\)
isomorphism from the Frobenius pullback. This is the direction used in
`IntegralRepresentation.traitVirtualTuple`.

`IntegralRepresentation.FixedTuple` consists of a representative over the
test scheme and an isomorphism from the pullback of its second translate
to its first translate. Its representative restricts to the isomorphism
class given by representability on each connected component. The
isomorphism includes the polarization relation, intertwining of the
algebra action, and compatibility with the translated away levels.

On a connected test scheme, `fixedTupleOfLegEquality` chooses a
representative over its sole component and uses equality of the two legs
to obtain the localized isomorphism there. Pullback along the inverse of
the component inclusion transports both the representative and the
isomorphism to the whole test scheme. The composition comparison for
pullback verifies the representative's class. The commutative square of
the base endomorphism with component inclusion, together with the
translation and pullback comparisons, gives the required source and
target of the transported isomorphism.

`traitVirtualTuple` applies this construction to the geometric fixed
points of the trait correspondence using `traitFixedPointHomEquiv`.
The endomorphism is induced by raising coefficients of the residue
closure to the residue cardinality raised to the indicated power.
