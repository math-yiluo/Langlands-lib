# Reflection loci on the cameral cover

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Definition 2.4.5
and the proof of Lemma 2.4.6, pp. 35–36, use the root hyperplanes to test
the condition on the fixed Weil restriction. This module gives the
field-valued point calculation and its consequence on the regular open.

For a point $x$ of the cover of an affine test, `Cameral.toralPoint`
restricts $x$ to the first tensor factor, the toral polynomial algebra.
The two restrictions of $x$ agree on the invariant ring by the balancing
relation (`toralPoint_base`).

`reflectionFixed_iff` says that in good characteristic $x$ is fixed by
$s_\alpha$ precisely when its toral coordinate kills the linear form
$\alpha$. Indeed, a fixed point assigns the same value to that form and
its negative, and two is nonzero in the target field when there is a
root. Conversely, if the form vanishes, then the reflection formula
shows that the toral coordinate agrees with its translate on each linear
generator. Extending first to polynomials and then by tensor induction
proves fixedness.

At such a point the full product discriminant vanishes. If the test
algebra inverts the discriminant there can be no such point, so every
equivariant map satisfies the root conditions. The same argument on
each further test algebra gives `Cameral.isIso_inclusion` for the natural
inclusion $J'\to J^1$ restricted to this base.
