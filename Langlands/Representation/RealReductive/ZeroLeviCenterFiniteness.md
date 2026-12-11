# Finiteness of central orbits after split specialization

`leviCenterSpecialization_surjective` lifts every central element of the
zero Levi to the center of the full Levi enveloping algebra. The complex
zero-Levi inclusion has a commuting complement, the complexified split
component. It therefore carries central elements to central elements.
The specialization composed with this inclusion is the identity, as
checked on the enveloping algebra generators.

`zeroLeviCenterFiniteness` takes a module-finite map from the ambient
center to the full Levi center. Its composition with the surjective
specialization is module-finite. If the composed map acts through a
character on a vector, the orbit of that vector under the zero-Levi
center lies in the complex span of the actions of finitely many module
generators. The proof uses commutativity of the zero-Levi center to apply
the character identity before each generator acts.

This yields the center-finiteness condition for a Levi coefficient after
the central action transfer associated with Langlands, *On the
classification of irreducible representations of real algebraic groups*
(1973), §4, equations (4.6)–(4.8) in the UBC typesetting.
