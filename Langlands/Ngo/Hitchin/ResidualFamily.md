# Residual quotient families with a torsor of frames

The residual action in the proof of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 4.15.1, p. 85, combines a local space with
the Picard stack. This module gives the corresponding construction on
families using the presentation by changes of frame.

For a `ResidualProduct` write $Y$ for the local space, $D$ for the local
group, $M$ for the frame group and $E$ for the framed group. Assume that
$M$ and $D\times M$ are affine, flat and locally of finite presentation
over the base. The given action of $M$ on $E$ must be multiplication via
the marking map. Over a test $X$, take a map $y:X\to Y$ and an object
$A$ of $[E/M]$.

`exists_family` produces an object $B$ of the residual quotient over $X$.
For every $f:U\to X$ and every $z:U\to E$ presenting $f^*A$ as an orbit
object, $f^*B$ is isomorphic to the orbit object of $(y\circ f,z)$.
The construction does not require a global frame of $A$.

Indeed, `includeFrames` sends $m$ to $(1,m)$. This acts on the product
by fixing $y$ and multiplying the second component by the image of $m$.
Pair the constant local coordinate over $X$ with the equivariant map from
the torsor of $A$. The base change adjunction and this action formula
prove equivariance along the inclusion. `exists_inducedFamily` then
extends the torsor and the map. The given presentation of $f^*A$ yields
a point of the original torsor by `orbitAtHom` and projection from the
pullback. Its value in the pair is $(y\circ f,z)$, giving the asserted
restriction formula.
