# Real and finite-place transfer on pure tests

Let \(K\) be a number field. Choose distinct real places indexed by \(I\)
and a finite set \(S\) of finite places. The radicand \(d\in K\) must
remain nonsquare at every selected place for the transfer construction.
The local endoscopic tori are the corresponding norm-one tori.

`Mixed.transferPair` acts on a pair of families of group tests. Its real
component uses `ProductRows.transfer` with the constants `realLambda`
of the chosen real character parameters, scales \(t_i\), group Haar
measures and torus measures. The latter are assumed Haar in the existence
theorem. At each finite place `Choices` supplies the character, scale
and two Haar measures of `FiniteSheets.Normalization`. The group and
torus tests there are Schwartz–Bruhat functions for the canonical
p-adic topology. `finiteTransfer` applies the chosen operator at each
place. These data impose no global relation between the normalizations.

`finiteValue` multiplies the finite test values at a tuple of torus points.
`finiteValue_continuous` follows from `FiniteSheets.tendsto_eval_atPlace`
and continuity of each coordinate projection in the topology used by
`LocalContinuous`. `finiteValue_transfer` expresses invariance under
inverting any subset of the finite coordinates. Expanding the product
of the local two-term averages gives `finiteValue_even`, including the
empty product when \(S\) is empty.

`SameLocalIntegrals` uses `SameEllipticIntegrals` in the Borel structure
of the canonical topology. It compares the regular stable elliptic
orbital integrals for all nonsquare local radicands and compatible
orbit measures, with the specified group measure. `SameFiniteIntegrals`
requires this at every place in \(S\).

`exists_finiteSource` chooses local preimages of all inversion averages
by `FiniteSheets.Normalization.exists_evenSource`. They have the same
stable elliptic integrals as an arbitrary fixed family of finite group
tests. `exists_evenSource` combines this choice with
`mem_range_realTransfer` at each real place. It therefore gives a single
map from target families to source families realizing the separate
inversion averages and preserving those prescribed finite-place integrals.
The construction uses choice and makes no assertion of linearity of
this map or of a restricted product over unselected places.
