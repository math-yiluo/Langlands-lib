# The original Borel and the direction of the descended Levi

In Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.2, p. 148, the original Borel $B$ lies in $P_0$. This fixes
the sign of the inequalities for a cocharacter defining $P_0$.
The same paragraph transports the Levi of the connected centralizer
to the barred group.

`DiagramOriginalBorel T C` records the choice of pinning of the
original ambient group over the separable closure. Its torus is
identified with the reference torus of the original Levi by `chart`,
compatibly with both inclusions. The bijection `index` takes the
simple roots in the original coordinates to the simple roots of
the pinning and respects root evaluations on all cocharacters.
The positive Borel is the dynamic parabolic of `pin.positiveGm`.
Its inclusion in the geometric generic fibre of the prescribed
parabolic is the field `contained`.

Let $x$ be the rational cocharacter on the neutral fixed torus
given by `DiagramOriginalDirection`. The map `C.fixed` includes
that torus in the diagram torus and conjugates it into the
reference torus. The lemma `reference` proves that after inclusion
in the original Levi the result on $x$ is just the base change of
its rational image. Indeed the latter is central in the Levi and
is fixed by the conjugation.

Next `pinned_parabolic` uses the commuting squares of the torus
and centralizer embeddings and compatibility of dynamic parabolics
with base change. It identifies the parabolic of the resulting
cocharacter in the pinning with the base change of $P_0$.
For `dominant`, the cocharacter defining the positive Borel
pairs strictly positively with each simple root. Inclusion of
parabolics implies inclusion of the sets of roots with nonnegative
pairing. Transporting the resulting inequalities by `index`
proves dominance in the original coordinates.

`DiagramOriginalDirection.restriction` takes the original Borel,
the two torus charts and geometric inner comparisons compatible
with those charts. It constructs `DiagramAmbientRestriction`
using this dominance result, `projected_central` on the endoscopic
side and the original cocharacter centralizer in the ambient
connected centralizer. Existence of the supplied charts and
comparisons is a separate geometric question.
