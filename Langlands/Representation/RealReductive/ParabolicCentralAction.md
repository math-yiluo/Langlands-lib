# The central action via parabolic projection

Knapp, *Representation Theory of Semisimple Groups* (1986), Proposition 8.22 and
(8.34)–(8.36), printed p. 225, projects the enveloping center to the Levi and
computes its action by evaluation at the identity. The split specialization in
the normalized induced picture is \(\nu+\rho_P\).

`inducedEvaluationRaw_generatorRightIdeal` extends the vanishing of evaluation
on real nilradical derivatives to complex nilradical generators and to their
right ideal. A term \(\iota(X)b\) first acts by \(b\) and then differentiates in
the nilradical direction \(X\).

`hasInfinitesimalCharacterOnHarishChandraModule_of_centerProjection` replaces a
central element under evaluation by its projected Levi element. Evaluation
intertwines the Levi action with its specialization
`leviCenterSpecialization`, so the inducing character gives the resulting
scalar. Inner type extends the identity from evaluation at one to evaluation on
every compact translate, which determines the induced vector.
