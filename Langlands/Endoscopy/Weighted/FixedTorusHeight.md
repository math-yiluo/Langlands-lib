# Fixing the torus that defines a Levi

For the centralizer height in Waldspurger §§4.3–4.4 and its use in
§5.4, consider a group automorphism fixing the defining split torus
of the Levi pointwise. `LeviTorus.restricts` restricts it to the Levi
by representability of the torus centralizer. The restriction fixes
the same torus inside the Levi. `invariant` uses injectivity of
restriction of rational characters to this torus to prove equality
of their evaluations.

`radical` chooses a regular cocharacter representing each chamber.
The automorphism fixes the cocharacter. Functoriality of its dynamic
unipotent subgroup thus gives stability of the specified radical.
`fixedIwasawa` combines these facts with preservation of the level.

`weightedMotion` specializes to the connected centralizer and a
common integral adjoint quotient. Its section supplies the action
and preserves the level by integrality. Only fixation of the
defining torus remains to be checked for this construction.
