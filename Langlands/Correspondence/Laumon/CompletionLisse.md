# Lisse isomorphism classes across completion of an end trait

Fix a field `k` and a prime `ℓ`. The henselian end field is `endField k`
inside `X = LaurentSeries k`, with the specified separable closures
`endGenericClosure k` and `SeparableClosure X`.
`endCompletionLisseFunctor` is pullback of arithmetic lisse sheaves
along `Spec X → Spec (endField k)`.

`endCompletionMonodromyEquiv` identifies the actual monodromy on the
completed stalk with the monodromy of the henselian stalk restricted
along `completionRestriction k`. It applies the field base change
comparison to the inclusion of separable closures and preserves the
stalk rank. Simplicity agrees for the sheaf and its pullback, since the
restriction is surjective and simple lisse sheaves have irreducible
monodromy.

Isomorphic completed pullbacks give isomorphic restricted monodromies.
Surjectivity of the Galois comparison gives an actual intertwiner of
the henselian actions, and full faithfulness of henselian monodromy
gives the isomorphism of the original sheaves. For essential
surjectivity, the inverse of the Galois comparison transports the
continuous monodromy of a completed sheaf to the henselian Galois group.
It is continuous because the Galois comparison is a homeomorphism.
Henselian field monodromy realizes that representation by a sheaf.
The forward comparison and full faithfulness on the completed end
identify its pullback with the given sheaf.
`endCompletionLisseClassEquiv` applies these facts to the skeletons of
the two lisse categories. Its value on the class of a sheaf is the
class of its pullback.

Laumon (1987), `laumon-1987-fourier-weil`, (2.1.1)–(2.1.2.1),
pp. 151–152, sets up the separable generic fiber functor, and
(2.4.1), p. 162, sets the local transforms over henselian traits.
The comparison here follows from the Library's field monodromy and
the comparison of the absolute Galois groups of the end and its
completion.
