# Trivial wild action on a generic-fibre complex trivialized over the tame closure

For the identity chart of an end trait, the geometric generic fibre is
the spectrum of the separable closure of the end field. Its map to the
punctured trait factors through the spectrum of the tame closure.
Every element of wild inertia fixes this latter map by the definition
of `endWildInertia`.

The action `traitGenericFibreAction` applies derived sections to the
adjoint of a composite: the transport of the counit of the
pullback–pushforward adjunction along the Galois automorphism `g`,
between two composition isomorphisms. The proof uses a lemma about
arbitrary categories and functors. Suppose the counit at the pulled-back
complex is, up to the composition isomorphisms, the image `LQ v` of a
map under a functor `LQ` fixed by the transport. Then naturality of the
fixing isomorphism shows that the transported counit equals the counit,
and its adjoint is the identity.

In the application, `LQ` is pullback along the projection
`traitGenericToTame` from the geometric generic fibre to the tame
closure. Wild inertia fixes this projection by the definition of
`endWildInertia`. The required coherences are associativity of the
composition isomorphisms `leftDerivedUpperStarCompOfEq`. The counit has
the required form by fullness. Its source and target are pulled back
from the tame closure. If the complex becomes the unit over the tame
closure, its pullback is also pulled back from the spectrum of the
algebraic closure of the finite field, through
`tameEndConstantsPoint`. The composite pullback from that spectrum to
the geometric generic fibre is an equivalence. This follows from
`upperStarFromPointModComp`, which describes pro-étale modules over
spectra of separably closed fields, together with the identification
of derived pullback with the underived functor on derived categories.
The equivalence makes the composite of the two pullbacks full, and the
counit lifts through the tame closure.

This applies to the geometric generic side of the nearby-stalk
comparison for the reference complexes of Laumon (1987),
Proposition (2.5.3.1), printed pp. 165–167.
