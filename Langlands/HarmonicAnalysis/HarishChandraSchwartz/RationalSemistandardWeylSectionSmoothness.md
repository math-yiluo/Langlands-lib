# Smoothness of the Weyl comparison in compatible compact charts

`nonempty_baseActualComparison` applies existence of the translated actual
comparison to the prescribed base normalization and its conjugate Haar.
The resulting base comparison in the dynamic compact charts preserves and reflects
finite smooth families in the coordinates of the intrinsic target torus.
`baseCompactComparison_finiteSmoothFamilies_iff` applies the regular
translated comparison using Laurent coordinates introduced through the
actual parameter equivalence. `baseCompactComparison_chart` evaluates
this comparison at the source chart of a fiber vector by applying the
certified pointwise map to the vector and taking its target chart.

`exists_realizes_of_dynamicCompactRestriction` assumes the pointwise
compact-chart identity for coherent intrinsic sections. It transports
finite smoothness through the two constant linear chart equivalences and
the conjugate torus coordinate change. The resulting equivalence of
smoothness conditions restricts the pointwise comparison to an
equivalence on smooth orbit sections.

`exists_realizes_of_dynamicCompactFibers` obtains that chart identity for
sections from an identity on individual parameter fibers. It reads the
source restriction at the corresponding literal twist. On the target
side, coherence permits evaluation at its conjugate followed by the
inducing transport to the literal target twist. Pointwise realization of
the ambient section equivalence then applies the identity on fibers.

The fixed compact induction and smoothness criterion are those of
Waldspurger, *La formule de Plancherel pour les groupes p-adiques* (2003),
IV.1 and VI.1. The regular comparison and its reverse use V.3.1–2.
