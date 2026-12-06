# The centralizer cocycle of conjugacy over a cover

Given a conjugator over a cover, its two pullbacks to a pair of cover
points give a coboundary in the ambient group. Since the conjugate also
comes from the base, the ratio of the two pullbacks centralizes the
original section. The represented centralizer therefore carries the
coboundary as a cocycle.

Conversely, an ambient trivialization of a centralizer cocycle gives a
conjugate over the cover. The centralizer equations show that this conjugate
agrees after pullback to every pair of cover points. Effective epimorphy
then gives a section over the base.

Let `y` and `z` be base sections whose pullbacks to the cover are
`g⁻¹ x g` and `h⁻¹ x h`. Suppose the cocycle of `h` is the twist of the
cocycle of `g` by a centralizer cochain whose image in the ambient group is
`c`. The conjugator `h` itself need not descend: for the multiplicative group
over the cover `Spec ℚ(√2) → Spec ℚ`, with `x`, `g` and all base sections
equal to `1` and `c = √2`, one may take `h = 1/√2`, whose two pullbacks
along the automorphisms of `ℚ(√2)` differ. What descends is the corrected
product `g⁻¹ c h`, which equals `1` in that example. In general its two
pullbacks agree by the twist equation, so it comes from a base point `s`, and
`s⁻¹ y s = z` because `c` centralizes `x`
(`centralizerCocycle_cohomologous_iff`). Conversely, if `s⁻¹ y s = z` over the
base and `q` is the pullback of `s`, then on the cover
`(g q h⁻¹) x (g q h⁻¹)⁻¹ = g q z q⁻¹ g⁻¹ = g y g⁻¹ = x`, so `g q h⁻¹`
centralizes `x`; it factors through the represented centralizer and defines a
cochain that identifies the two cocycles. (Mathlib's `IsConj` witness `w`
satisfies `w y w⁻¹ = z`, so it plays the role of `s⁻¹`; the Lean proof
accordingly takes `q` to be the pullback of `w⁻¹`.) Thus equality of cocycle classes corresponds to
conjugacy over the base.

The quotient equivalence `conjClassesOnCoverEquivCentralizerCohomologyKernel`
is the resulting fixed-cover descent statement. Its domain is the set of base
sections conjugate to `x` over the cover, modulo conjugacy over the base. Its
codomain is the set of centralizer cocycles that become trivial in the ambient
group, modulo the cochain relation. The map sends a section to the cocycle of
any cover conjugator; the cohomology comparison gives injectivity, and descent
of an ambient trivialization gives surjectivity.

## Source

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275
(1986), printed p. 366, works with a connected reductive group `G` over a
local field `F` of characteristic zero whose derived group is simply
connected. There the centralizer `I` of a semisimple element is connected,
stable conjugacy agrees with geometric conjugacy, and the conjugacy classes in
the stable conjugacy class of a semisimple element are parametrized by
`ker[H¹(F, I) → H¹(F, G)]`; §4.1, printed p. 378, likewise conditions its
parametrization on connectedness of the centralizer. In §9.6, printed p. 394,
`F` is a number field, `I` is the connected centralizer, which equals the full
centralizer under the simply connected derived-group assumption stated there,
and equation (9.6.2) gives the number of rational conjugacy classes in the
adelic conjugacy class of a contributing element as
`|ker[ker¹(F, I) → ker¹(F, G)]|`. The equivalence here is the fixed-cover
descent step underlying these parametrizations, over an arbitrary base and for
a represented full centralizer, with no connectedness or reductivity
hypothesis. The arithmetic count uses Galois cohomology and imposes in
addition that the classes be trivial locally at every place.
