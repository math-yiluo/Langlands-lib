# Pulling back a twisted morphism in a line frame

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5, pp. 60–61,
uses the pullback of the twisted toral quotient along a Hitchin parameter.
The comparison below explains why the properties of the quotient before
the line bundle twist suffice for this construction.

Suppose that $\varphi:C\to C'$ is equivariant for two dilations over $Y$.
Let $T,T'$ be their twists by a line bundle $D$. For $x:Z\to T'$ and a
frame $e$ of $D$ on $Z$, write $x_e$ for the corresponding map to $C'$.
`Dilation.Equivariant.chartPullbackIso` identifies $T\times_{T'} Z$ with
$C\times_{C'} Z$ over $Z$, where the second product uses $x_e$. The first
projection after this isomorphism is `chartLift`, the source projection
expressed in the induced frame. To prove the pullback property, base
change both morphisms to $Z$. The frame isomorphisms give a Cartesian
square by equivariance. Pasting with the projection squares and using
the pullback adjunction gives the claimed two projections.

A morphism property stable under base change and Zariski local on the
target therefore passes from $\varphi$ to the twisted morphism. The proof
uses a cover of the twisted target by framed neighborhoods. For an
invariant open, the coordinates on each neighborhood of the twisted
open factor through the original open, so the same proof applies to
the restriction. In particular `twistedCover` inherits finiteness,
flatness and surjectivity from the outer twist's cover, and its restriction
to `twistedRegular` inherits étaleness from the corresponding restriction
before twisting by $D$. Each assertion assumes the indicated property
of the original map.
