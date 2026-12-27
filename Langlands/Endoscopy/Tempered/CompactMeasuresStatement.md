# A volume convention for ordinary orbital integrals

Let \(G\) be connected reductive over a nonarchimedean local field \(F\)
and fix an ambient Haar measure \(dg\) on \(G(F)\). At each regular Lie
element \(x\) whose full centralizer is a maximal torus, write \(T_x\)
for its stabilizer in \(G(F)\).
`KernelRows.CompactNormalized` requires the Haar measure of \(T_x\) to
give volume one to its largest compact open subgroup.

`CompactMeasuresStatement` asserts the following properties.

* There is a unique system of stabilizer measures and compatible
  left quotient measures on \(T_x\backslash G(F)\) with this normalization.
* Conjugation carrying \(T_x\) to \(T_y\) carries their stabilizer measures
  to one another. This is `LieKernel.CoherentMeasures`.
* For a kernel equipped with this system and with convergent orbital
  integrals, `KernelRows.term` has `OrbitTerm.UnitVolume` at every such
  \(x\), for every complex weight.

This is a derived measure comparison for passage between group and Lie
orbital integrals in the use of the local character expansion in AGIKMS,
Appendix D.4. It gives the centralizer normalization used in
`ChartClassesStatement`. Self-dual measures on the additive Cartan
subalgebras still depend on the bilinear pairing and additive character.
No equality between these additive measures and group Haar under the
exponential is asserted here.
