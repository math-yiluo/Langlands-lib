# Naturality of the character pairing and of the comparison with the localization kernel

The module `Langlands.Stabilization.Elliptic.TorusShaPairingNatural` proves the naturality of the
duality steps of [TorusShaPairing](TorusShaPairing.md) and of `KerOneFiniteLevel.kerOneEquiv` in a
morphism of representations $\varphi : X \to Y$.

## The character pairing

`pull` is the pullback along $\varphi$ of first cohomology with coefficients in
$\operatorname{Hom}(-, \mathbb C^\times)$ (the Library's `CharacterDuality.pullH1`), and
`homologyMap` the map induced by $\varphi$ on first homology modulo the corestrictions from a
family of subgroups (`homologyMap_mk`). `pull_mem_sha` shows that pullback preserves the classes
trivial on all the subgroups (by the adjunction `CharacterDuality.toChar_map`), giving `pullSha`,
and `shaCharEquiv_natural` states the naturality of the character pairing:

$$\text{shaCharEquiv}_Y(s)(\varphi_* q) = \text{shaCharEquiv}_X(\varphi^* s)(q).$$

## The localization kernel

For representations $\rho_X, \rho_Y$ of $\operatorname{Gal}(\bar F/F)$ with open kernels,
identified with $X, Y$ through restriction to a finite Galois extension $E$, and a morphism
$f$ of the dual-torus representations `centreRep ρY ⟶ centreRep ρX` dual to $\varphi$ (hypothesis
`hf`), `kerOneEquiv_natural` shows that pulling back along $\varphi$ corresponds to the map
`coeffMap f 1` on continuous cohomology:

$$\text{kerOneEquiv}_X(\varphi^* s) = (\operatorname{coeffMap} f\ 1)(\text{kerOneEquiv}_Y(s)).$$

The proof evaluates both inflated cocycles (`KerOneFiniteLevel.inflateH1_mk`,
`val_inflateCocycle`) and uses the Library's `ProfiniteCohomology.cohomologyMap_cohomologyπ` and
`cochainOf_cocycleι_cyclesMap`.
