# Stable and elliptic coordinates on the regular orbital quotient of SL₂

Fix a group Haar measure, and let $\mathcal T$ be `RealSheets.groupTests` over the reals or the Schwartz–Bruhat space over a p-adic field. Use the quadratic tori of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75. Choose a family of nonsquares meeting every nonsquare class, and for each one choose a torus Haar measure, an additive character parameter and a pinning parameter. Repeated presentations are allowed.

Write $\sim_O$ for equality of regular semisimple orbital integrals (`regularOrbitSetoid`) and $\sim_S$ for equality of the regular elliptic stable integrals and split regular orbital integrals (`realStableSetoid` or `padicStableSetoid`). Let $C$ denote the families satisfying `RealTransferCoefficients` or `PadicTransferCoefficients` with the chosen parameters. These require compatibility across all changes of quadratic generator, with rapid decay in the real case and finite support at each index in the p-adic case.

`realOrbitProduct` and `padicOrbitProduct` give bijections of sets

$$
 \mathcal T/{\sim_O}\;\simeq\;(\mathcal T/{\sim_S})\times C,
 \qquad [f]_O\longmapsto \left([f]_S,\left(\theta\mapsto\int_{T_i}f^{T_i}\theta\,dt_i\right)_i\right).
$$

Here $f^{T_i}$ is the ordinary transfer for the specified data. The projection lemmas ending in `fst` and `snd` compute both coordinates on representatives. The stable coordinate ranges over classes of group tests, so this description does not require a separate characterization of stable orbital data.

The construction combines two results for this model. `OrbitSeparation` proves that the coordinates agree precisely on pairs of tests with equal regular orbital integrals. This gives a well-defined injection. For surjectivity, choose a representative of the prescribed stable class and apply `TraceCharacterImage` with that reference test and the prescribed coefficients. It gives a single test with both coordinates. The inverse is defined by bijectivity and takes values in orbital classes.
