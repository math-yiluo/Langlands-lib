# Local changes of coordinates preserving powers

`PreservesPowerCoordinates` requires a multiplicative automorphism of the
extension to preserve projection and to act identically on the preimage of
the determinant power subgroup. In particular it fixes every lift of an
$n$th power, including coefficient elements and scalar power lifts.

For a character $\delta$ as in `IsLevelCorrection`, `IsLevelCorrection.equiv`
sends $x$ to $\iota(\delta(x))x$. This construction uses the centrality of
$\iota(\mu_n)$ and the triviality of $\delta$ on that subgroup. Its inverse
multiplies by $\iota(\delta(x))^{-1}$. Local constancy gives continuity of
both maps in the topology of the splitting. The map preserves power
coordinates by construction. For a genuine central character with the
prescribed coefficient values, the pullback is trivial on the central part
of the lifted level by the defining cancellation identity.

`PreservesPowerCoordinates.matching` uses `kpTrace_coverOrbitalIntegral_equiv`
to pass from the Hecke integral identity for a pulled back test to the
identity for the original test, at any chosen lift of the power. The separate
formula `kpTraceInsertWord.comp_hom` moves a pullback through an ordered word
of convolutions by induction on its letters. Both calculations keep the
measures on the integration domains fixed.
