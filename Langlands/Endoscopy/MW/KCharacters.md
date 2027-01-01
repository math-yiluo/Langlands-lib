# The characters of a real twisted K-triplet

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.11, p. 16, use a common class in $H^1(W_{\mathbb R},Z(\widehat G))$
to determine characters $\omega_j$ of the component groups $G_j(\mathbb R)$.
`KTriplet.omega` gives these characters using `TorusLLC.realTorusLaw`.

More generally `A.componentCharacter L j` uses any fixed real torus law $L$.
It chooses a geometric pinning in component $j$, transports the given class
by the frame comparison on cocharacters, then evaluates by `TorusLaw.pinned`.
`KCharactersStatement` asserts that this gives a continuous character, agrees
with the original triplet at its starting component and has the same value
using any pinning and any transport satisfying `TransportsClasses`.

`A.withComponent j q T h` takes the same underlying real K-space and uses $T$
as the starting triplet. When $T$ has the transported class, its character
agrees with the indicated component character and the change of starting
component leaves the character on every component unchanged. The existence
and uniqueness of this transported $T$ for every $j,q$ are the last assertion
of `KTripletStatement`.
