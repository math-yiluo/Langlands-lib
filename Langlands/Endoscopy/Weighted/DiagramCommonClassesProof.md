# A single family of representatives for all integral twists

`diagramCommonClasses` proves
[`DiagramCommonClassesStatement`](DiagramCommonClasses.md), the comparison
behind the common representatives in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, pp. 153–154, (3)–(4).

The closed embedding of the intersected model gives a closed embedding
of generic fibres. Precomposing with the alignment isomorphism preserves
the image on geometric points. Composing the target torus comparison
with the centralizer embedding takes its auxiliary conjugating element
into the neutral subgroup \(N\), by naturality of inner automorphisms.

Take a splitting from the parameter and the isogeny from `diagramIsogeny`.
Specialize the descent property at the transported central term and
this splitting. It gives the regular coordinates, the geometric torus
image of \(Z_0\), and the realization of the barred class and central
term. The forward elliptic face and the restricted shift now give
`diagramForwardRepresentatives` for this class. In particular the
smaller shifted class is nonempty. The choice of these two Levi groups
and their classes precedes the choice of any twist.

For each integral twist, `diagramIntegralTwist_exists` gives a correction
with the required model comparison. For every such correction the
larger torus map transports by `DiagramIntegralTwist.transport` and the
smaller one by `diagramForwardRestrictedTransport`.

Apply `diagramDescentTransport` to the range of the included family
in the larger Lie algebra. The rational adjoint action is defined using
the coefficient point of a section. The coefficient equivalence is
surjective, so coverage and separation hold for the affine presentation
of rational points as well. The two presentations give the same rational
conjugate subgroup by `mem_rationalConjugate_iff`. The differential is
bijective onto the transported class. Its injectivity there and separation
of the original family recover equality of indices from equality of
images. The transported separation property then recovers the indices
even from conjugacy of images by this subgroup. This works for each
base point in the smaller shifted class.
