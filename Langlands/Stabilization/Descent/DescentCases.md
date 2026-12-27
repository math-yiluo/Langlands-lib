# The vanishing cases in global descent

`DescentCasesStatement` assembles the support arguments of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.3.7, p. 794. For a parameter $X$ with $S(X)\subseteq V$,
`DescentLocus` imposes the following four conditions.

1. The level also satisfies $S(X,\tilde K)\subseteq V$.
2. The parameter is elliptic in the cocharacter coordinates.
3. Its image is realized by a stable class at each place.
4. Both central character restrictions are trivial.

If one condition fails, the invariant distribution and the auxiliary
expansion in VII.3.3 are both zero. This assertion includes exceptional
parameters. `RestrictedDescent` retains the nonexceptional hypothesis of
VII.3.3 and asks for equality on the simultaneous locus. The statement
asserts its equivalence to `VII33Statement`.

The implication is conditional on `SupportData`. Its local diagrams,
outside changes and descent germs are the inputs of `ExpansionSupport`.
The rational support, localization and place hypotheses identify the
classes contributing to the invariant side. The rational cocharacter
models and ellipticity test are those of `EllipticSupport`. The final
inputs are the character diagrams of `DiagramCharacter` and the rational
comparison and support of `CentralCharacter`. These encode the local
and rational-class results used by MW in passing from a single summand
to its parameter. The reduction does not assume VII.3.3.
