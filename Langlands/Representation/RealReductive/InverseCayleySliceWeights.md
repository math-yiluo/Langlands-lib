# Weyl exponents on the two sides of an inverse Cayley transform

These formulas provide the common indexing of exponential terms for the wall comparison in Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 434–436 and 462. They are derived from the quarter-turn formulas with the normalizations of `RealCartanCayleyCentralCharacter` and `RealCartanWallAction`.

`inverseCayleyForm` extends a form on the original real Cartan, composes it with the inverse of the complex Cartan isomorphism and restricts it to the adjacent real Cartan. This preserves the shifted central character by naturality and the trivial action of the inner exponential on the center. For a family satisfying `IsCompactCorootTransport`, pullback along the same isomorphism preserves that condition.

`inverseCayleyWeyl` conjugates the reflection groups by the complex Cayley map in exponential chart coordinates. Evaluation of a Weyl translate on a transported vector is unchanged. This works for every parameter, so one indexing serves for the regular parameter and its translate. In particular, tangential weights agree on the root kernel, and the real split rates agree on its split part.

The complex Cartan isomorphism takes the coroot $H$ to $-i(E-F)$. Thus the new form takes the value $i$ times the original coroot value on $E-F$. For a real coroot-regular parameter each Weyl translate has real coroot value, twice its rate $r$ on `splitNormal`. Therefore the normal terms in the two exponents at distance parameter $t$ are $2rt$ and $2irt$. The last two public formulas include the common tangential term.
