# The Picard orbit at the trivial framed torsor

This is a step toward the principal homogeneous space assertion in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 3.3.1,
p. 42. The calculation works on any stable locus containing the
trivial framed torsor. The groups \(J,G\) on the disc are affine and
flat, and \(G\) is locally of finite presentation. A homomorphism
\(\theta:J\to G\) specifies the frame condition for the twisting
action. Existence of twists is an explicit hypothesis.

`Framed.IntegralAction.atUnit` acts on the trivial \(G\)-torsor by
\(g\mapsto g\theta(h)^{-1}\) for \(h\in J\). This commutes with left
translation, and at the identity it satisfies the required punctured
frame condition.

Given an equivariant map \(i:P\to Q\) along \(\theta\) that preserves
frames, `Along.twist` presents \(Q\) as the twist of the trivial torsor
by \(P\). The quotient map sends \((p,g)\) to \(g\cdot i(p)\).
`twist_atUnit` checks the induced frame by evaluating at \(g=1\).
Using this presentation in the formula for the action proves
`Picard.act_unit_val`, which identifies the orbit map in the
Grassmannian with extension of structure group. `Picard.act_unit_iff`
characterizes equality to any specified class by the existence of
such a framed map. For the converse direction one composes the map
to a chosen extension with the isomorphism given by equality of classes.
