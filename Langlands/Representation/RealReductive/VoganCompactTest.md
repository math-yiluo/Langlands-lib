# A projective module representing compact multiplicities

For a compact type \(\tau\), `projectiveModule` packages the algebraic induction
\[
 U(\mathfrak g_{\mathbb C})\otimes_{U(\mathfrak k_{\mathbb C})}\tau
\]
as a module for the Harish-Chandra pair. This application of `CompactEnvelopingInduction` allows the test for a compact multiplicity to be used with the complexes of pair module maps.

`testRestriction` evaluates an arrow to \(X\) on \(1\otimes x\). The formula for the compact action on pure tensors makes this a compact intertwiner. Conversely, a compact intertwiner respects the compact Lie actions by `intertwiner_lie`, hence extends uniquely by `compactEnvelopingInductionUniversal`. These facts give the linear equivalence `testEquiv` between the arrow space and the space of compact intertwiners.

`projectiveModule_projective` proves the lifting property even when the target modules belong to another universe and the lifting map is only known to contain the given values in its image. Restrict the given arrow to the generators. The compact representation of the module through which we lift is semisimple by continuity and local finiteness. Thus `Zuckerman.lift_of_semisimple` lifts the restriction equivariantly. Extend this lift to the induced module and compare its composite with the original arrow on the generators. The injectivity of `testEquiv` gives equality everywhere.
