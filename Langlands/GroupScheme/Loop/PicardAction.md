# The Picard action on a stable locus

`Picard.Stable θ X` asks that each representative of a class in \(X\)
admit an integral action whose twists remain in \(X\).
For affine \(J,G\), with \(J\) commutative, flat and locally of finite
presentation, `Picard.mulAction` makes \(X\) a set with an action of
`Picard.commGroup`, given `TwistedTorsorStatement`. This abstracts
the twisting procedure of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.3, at a fixed coefficient algebra.

`act_val` computes the action using any representatives, integral
action and twisted torsor. Independence follows from `twist_rel`.
The residual action on a twist has the same frame formula as the
original action. Thus the associator of twisted torsors identifies
the frames of the two sides of the multiplication law. For a trivial
twisting torsor the isomorphism specified by the unit section gives
`act_loop`, which changes the frame by left translation by the image
of the loop under \(\theta\). Taking the unit loop yields the unit law.
