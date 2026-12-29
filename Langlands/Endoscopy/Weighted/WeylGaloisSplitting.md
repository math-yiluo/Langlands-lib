# Locally constant primitives for the Weyl comparison

This is an auxiliary cochain argument for the arithmetic comparison in the normalization problem of Mœglin–Waldspurger I.6.3 (13), p. 164. It strengthens the calculation in `WeylCup` under explicit local constancy hypotheses. The intended dense homomorphism is the projection of the local Weil group to the absolute Galois group.

`ExtendsLocally` asks that a function be the restriction of a locally constant function. Composition and the diagonal lemma allow specialization of such functions along a varying index which itself extends locally. `LocallySplit` requires a locally constant primitive for a multiplicative two-coboundary. An abstract primitive on the dense subgroup would not by itself furnish this property.

For a splitting of the Weyl extension, let $w(g)$ denote the twist, $j$ the reference action, and $f$ the extension cocycle. The scalar of the twisted lift is the product of the scalar of the lift of $w(g)$ and $f(\rho(w(g)),j(g))$. It therefore extends if $w$ extends and the mixed values extend for each fixed Weyl element. Expanding multiplication in the extension shows that the differential of this particular scalar cochain is the quotient of the two pulled back cocycles.

`Splitting.galois` takes locally constant representatives of the two pullbacks on the larger group. The coefficient action must agree on the dense subgroup and have locally constant orbits. These facts make the differential of the lifted cochain locally constant. Equality on the dense product now proves the differential equation everywhere. This supplies the locally constant primitive without identifying any arithmetic pairing.
