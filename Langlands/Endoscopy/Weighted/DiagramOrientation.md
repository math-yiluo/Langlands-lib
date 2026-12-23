# Signs on root embeddings outside the parameter support

The comparison in Mœglin–Waldspurger I.6.3(13) involves inversion
products. After the [reduction by induced parameters](DiagramReduction.md),
there are still rows outside the support of these parameters.
`DiagramTransferRoots.Outside` gives their embeddings with both signs,
so they can be used in the [signed action](RootOrientation.md).

A symmetric row has one copy of its embeddings. Opposition composes an
embedding with the sign involution of the root field. An asymmetric row
has two copies exchanged by opposition. In both cases the Galois action
is by postcomposition, hence commutes with opposition.

`positiveOutside` uses the gauge on symmetric rows. On asymmetric rows
an embedding gives a positive root on the first copy exactly when it
belongs to the specified positive set, and on the second copy exactly
when it does not. This proves `positive_opp` and defines `orientation`.
For a positive root, `outside_inverts` identifies the negative sign
of the induced permutation with the inversion test of the diagram's
coroot system. The proof checks membership after inverse transport,
separating the two copies in the asymmetric case.
