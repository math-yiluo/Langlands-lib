# Sections over a separable closure and monodromy

Laumon (1987), (2.1.2)–(2.1.2.1), describes the action on a stalk over a
separable closure by transport at the geometric point. Here the geometric
point has values in the algebraic closure of the separable closure. An
automorphism acts by precomposition on finite étale fibres, so its transport
on lisse stalks is restriction along the lifted automorphism by
`LisseMonodromy.mono_galoisToAut_hom_app` in `FieldMonodromyBaseChange`.
The comparison with sections over the separable closure is the germ
isomorphism for its strictly henselian spectrum. The two actions agree
because the lifted automorphism commutes with the map down to the spectrum
of the separable closure.

For a weakly étale morphism from the spectrum of the base field, inverse image
is computed by restriction along the functor that composes site objects with
that morphism. The separable-closure objects before and after composition
are identified by the identity of the spectrum. Naturality of the inverse
image comparison and of the germ isomorphism gives the Galois-equivariant
comparison `fieldPullbackStalkIso`.
