# Realizing the global factor by the rigidified Picard group

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.5.6–4.5.7,
pp. 62–63, uses a trivialization at a mark to present the Picard stack.
Here that presentation supplies the global factor for the residual action
in the proof of Proposition 4.15.1, p. 85.

Let $p$ be a parameter over $\operatorname{Spec}\Omega$ and $x$ a mark.
Assume $J$ smooth and commutative, and let $E$ be a
`RigidifiedRepresentation` for these data. For a group scheme $D$ acting
on $Y$ and a homomorphism $g$ from $D$ to the framed group,
`RigidifiedRepresentation.residualProduct` uses $g$ for gluing and the
marking homomorphism of $E$ for the action of the group at $x$.

`parameterTestId` identifies the test curve at the identity with the
original family over the parameter, respecting their maps to the
coefficient scheme. It comes from pulling back the identity isomorphism
on the underlying parameter scheme. `unframedPoint` specializes the
universal framed torsor at a point of the group and transports the
underlying torsor to the original curve by this identification.

For algebraically closed $\Omega$, `residualFrameModel` constructs a
`FrameModel` with values in the original groupoid of $J_p$-torsors.
Reindexing along the inverse identification is an equivalence. Take a
preimage of a given torsor, choose a geometric section of its pullback
at the mark, and use classification of framed objects to obtain a point
above the given torsor. Full faithfulness of reindexing and `frameArrows`
give the arrow bijection, with the scalar acting by the marking
homomorphism. To compare products, pull back a contracted product of the
two framed representatives and change its group by the base change
isomorphism. The map from any other product induced by the two identities
is an isomorphism. `point_product` identifies the resulting class with
the product point. Existence of the representation and the gluing
homomorphism are hypotheses throughout this application.
