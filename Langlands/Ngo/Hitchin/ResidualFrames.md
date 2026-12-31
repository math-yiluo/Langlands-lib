# Global torsors and changes of frame in the residual quotient

The residual action in the proof of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 4.15.1, p. 85, involves the global Picard
stack. This module computes its contribution to the arrows when presented
by a group of framed points. The choice of a presentation and the following
calculation are internal to this description of the quotient.

Fix a commutative group scheme $H$ over a scheme $C$, with affine, flat,
locally finitely presented structure map. For a residual product $R$ and a
test $T$, `ResidualProduct.FrameModel` assigns an $H$-torsor $U(z)$ to
each framed point $z$. It requires that every torsor arise up to
isomorphism, that arrows from $U(z)$ to $U(z')$ correspond bijectively to
frame changes $m$ with $\operatorname{mark}(m)z=z'$, and that any
contracted product of $U(z),U(w)$ be isomorphic to $U(zw)$.

`differenceArrows` converts isomorphisms $L\simeq B'^{-1}\otimes B$
into arrows $B\to B'\otimes L$. It reverses the isomorphism, uses full
faithfulness of tensoring by $B'$, and identifies the source by the
counit. For chosen lifts $z,z'$ of $B,B'$ and an identification of
$U(\operatorname{glue}(d))$ with $L$, `FrameModel.comparison` transports
this bijection through the contracted product and applies the frame
bijection. The resulting equation is
$\operatorname{mark}(m)z=z'\operatorname{glue}(d)$.

When the residual acting group is flat and locally of finite presentation,
`changeFrame` inserts a change of frame into the quotient with identity
local translator. Applying this to the chosen lift of $U(z)$ gives
`liftPointIso` for every local point. These calculations concern arrows
at the specified test and do not assert compatibility with composition.
