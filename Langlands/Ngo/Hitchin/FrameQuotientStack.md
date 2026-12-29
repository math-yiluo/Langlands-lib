# The Picard stack as the quotient by change of frame

Fix a field-valued parameter $p$ and a mark $x$. Let $M$ be the fibre
of the commutative coefficient group $J_p$ at $x$. Assume the coefficient
group $J$ is smooth and $E$ is a `RigidifiedRepresentation` of the
framed Picard classes by a group scheme $H$. The stack presentation of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), motivates the following construction.

`frameQuotientStack` is the pseudofunctor $[H/M]$ for the action by
change of frame. Its objects over a test $T$ are $M_T$-torsors with an
equivariant map to $H_T$. `toFrameQuotientStack` is a strong
transformation from `parameterStack X J p` to this quotient. On $T$ it
sends a torsor on the test curve to its torsor of frames with the map
classifying the tautologically framed family. The restriction
isomorphism is `frameTransferIso`. We use its identity and composition
laws to construct the strong transformation, lifting the morphisms in
the quotient groupoids to the universe used by the stack API. The
lift acts componentwise on the comparison isomorphisms, so all three
compatibilities follow by applying `ULift.up` to equalities.

Assume in addition that $J$ is affine over its base. Then both sides
are fppf stacks. For the source this is `parameterStack_isStack`. For
the quotient, affineness passes to $M$ by two base changes, so torsor
descent with an equivariant map gives `frameQuotientStack_isStack`.
`toFrameQuotientStack_isEquivalence` proves that the transformation is
an equivalence on every test over the parameter field. Its component
is the composite of the equivalence of `FrameQuotientEquivalence`
with the equivalence lifting morphisms. The construction uses the given
representation throughout and makes no assertion about its existence.
