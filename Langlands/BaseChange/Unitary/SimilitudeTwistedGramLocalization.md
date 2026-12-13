# Change of coefficients for twisted Gram coordinates

Given a $k$-algebra map $f:R\to S$, extend it to $L\otimes_k R$ by fixing $L$. This map commutes with the cyclic action and carries the inclusion of $R$ to the inclusion of $S$ composed with $f$.

`GramReference.map` transports a solution of both reference equations using functoriality of the orbit product and the resolution. `TwistedGramWitness.map` applies the induced maps to the conjugator, centralizer unit and Gram parameter. The ordered norm commutes with these maps, as do the left Gram and the inclusions of the centralizer and fixed algebras. `IsTwistedGramCoordinate.map` then transports the cyclic resolution coordinate and passes to the induced map on norm quotients. In particular this applies to localization from the ground field to its adèles.
