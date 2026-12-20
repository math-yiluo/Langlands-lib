# Mixed Weil complexes and localization

The theorem `weilMixed` proves `WeilMixedStatement` by tracking witnesses
for `WeilMixed ι`. A witness $w$ is one real number such that for every
integer $b$, the ordinary cohomology sheaf $H^bK$ has a finite filtration
with punctually $\iota$-pure quotients of weights at most $w+b$.

`WeilMixed.stableUnderRetracts` keeps the same $w$ by
`WeilComplex.IsMixedOfWeightsAtMost.of_retract`. Indeed, every cohomology
sheaf of a retract is a retract of the corresponding cohomology sheaf.
This also gives invariance under isomorphisms.

`WeilMixed.triangulated` takes $0$ as a bound for the zero complex since
all its cohomology sheaves vanish. The identity $H^b(K[n])\simeq H^{b+n}K$
gives the witness $w+n$ for $K[n]$. For a distinguished triangle with
mixed first and third terms, `mono_weight` enlarges their respective bounds
$a,c$ to $\max(a,c)$. The fixed-bound result `of_distTriang` then gives
the same bound for the middle term.

For a quasi-compact open immersion $j$ and a closed immersion $i$ with
complementary images, `upperStar` preserves the witness on each piece.
Conversely, take the maximum of the two local bounds. Extension by zero
along $j$ and direct image along $i$ preserve that common bound. Applying
`of_openClosed` to the ends of the localization triangle
$$
Rj_!j^*K \longrightarrow K \longrightarrow Ri_*i^*K \longrightarrow
(Rj_!j^*K)[1]
$$
gives the bound for $K$. Complementarity only concerns the underlying
images, so this argument also applies to a nonreduced closed complement.

Finally, for a separated finite type morphism $f$ to a separated finite
type $k$-scheme, `WeilComplex.IsMixedOfWeightsAtMost.derivedLowerShriek`
in `WeilConjectures.DeligneLaumon.Reduction.DirectImage` gives the same
witness $w$ for $Rf_!K$.
