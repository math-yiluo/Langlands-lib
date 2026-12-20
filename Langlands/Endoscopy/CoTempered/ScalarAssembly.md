# Applying the scalar equation on the local packet

`ScalarAssemblyStatement` combines the reductions of §§6–7 of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3. It gives
the scalar part of the argument for Theorem 1.10.5(2), conditional on
realizations of the induction, duality and diagram constructions.

Fix one `LocalSystem` and group `G`. Assume `PacketInput G`,
`TemperedInput G` and the tempered pairing bijections in degree at most
that of `G`. Use an assigned Aubert family on the table for `G.extension`.
The other inputs are packet coordinates and `ScalarModels` over this same
table. They apply to co-tempered rows of `G` and of strictly smaller
degree with the same extension.

* The charts and `Factors` give a cut on each parabolic with at least two
  blocks and the comparison maps on the models of the resulting triple.
* `normalized` includes the unit, naturality, composition, multiplicative
  extension and residual scalar identities on this system's operators.
* `swap` identifies the original induction, its counts and the dual images
  of the summand maps. In the one-block case it also supplies normalization
  on the original induction and the comparison of the two reflection
  operators on the whole induction, allowing the two support spaces.
* `diagram` supplies `StarStage` on each realized one-block count. This
  includes the data for choosing the highly non-tempered summand, removing
  the bad part, computing the equation by induction, and identifying the
  two paths in the specialized diagram.

Under these assumptions the conclusion is `(L.ops G.extension).Scalar
(G.key ψ)` for every co-tempered `ψ` of `G`. Thus each presentation has
realized counts and each word acts by the component character on every
embedding of every marked summand. The formula uses the same pairing,
induction and normalized self-map throughout. This reduction does not
construct the analytic models from the packet axioms. The distributional
consequence requires a further trace argument.
