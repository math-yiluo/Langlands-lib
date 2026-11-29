# Recombining function tests on the clopen coset pieces of a probe

## Setting

`K` is a complete ultrametric field in universe `u`, `G` is a group in
universe `z`, and `H` is a subgroup of `G`. No topology on `G` is used
in this module. `X` is an object of the analytic localization over `K`,
`K.CompatibleAnalyticCategory.{u, max z v}`; the universe `max z v`
admits the disjoint union indexed by `G ⧸ H`. `χ : G →* Aut (op K)` is a specified
action of `G` on the opposite field object, and
`ρ : H →* Aut (withField K X)` is an action of `H` on `X` by
automorphisms of `SpaceOverField` whose field component at `h` is
`χ h`; this compatibility is the hypothesis `hχ`.

`space H X χ` of `SemilinearInducedSpace` is the disjoint union over
`G ⧸ H` of the scalar-twisted copies of `X`, and
`actionMap H X χ ρ hχ g` is the endomorphism of this union given by
`g : G`, with field component `χ g`. `pointCoset` of
`SemilinearInducedProbePartition` is the locally constant function on
the underlying space of the union that sends a point to the coset of
its copy.

`U` is a `SemilinearAffinoidProbe` of `space H X χ`, with full
greatest-chart algebra `U.algebra` and inclusion arrow `U.arrow`.
`probeCoset H X χ U`, written `q` below, is the locally constant
function on the Banach spectrum of `U.algebra` obtained by composing
the greatest chart, the point map of `U.arrow` and `pointCoset`. For a
coset `c`, `clopenFiberChart q c` of `AffinoidClopenPartition` is the
rational chart of `U.algebra` whose locus is the fibre `{x | q x = c}`;
its algebra is the full algebra of that clopen piece and its `baseMap`
is the restriction from `U.algebra`. The fibre may be empty.

The remaining data are an element `g : G`, an arrow `a` of
`SpaceOverField` from the source of `U` to itself, not assumed
invertible, and the restriction square
`a ≫ U.arrow = U.arrow ≫ actionMap H X χ ρ hχ g`. The bounded ring map
`U.boundedPullback a : U.algebra → U.algebra` is that of
`SemilinearAffinoidProbeComparison`.

## Declarations

`probeCoset_boundedPullback` proves, for every point `x` of the
spectrum of `U.algebra`, that the image `x'` of `x` under the map of
spectra induced by `U.boundedPullback a` satisfies `q x' = g • q x`.
The proof computes the chart point of `x'` with `boundedPullback_chart`
of `SemilinearAffinoidProbeTest`, moves it through the restriction
square, and applies `pointCoset_actionMap`.

`probeCosetPullback` takes in addition a coset `c` with `g • c = c`. It
is the bounded ring map from the algebra of `clopenFiberChart q c` to
itself given by `boundedClopenPullback` of `ClopenBoundedPullback` for
`U.boundedPullback a`. The hypothesis of that construction, that the
map of spectra sends the fibre of `c` into itself, follows from
`probeCoset_boundedPullback` and `g • c = c`. By
`boundedClopenPullback_apply_baseMap` it commutes with the two
restrictions from `U.algebra`. The coset `c` need not be a value of
`q`.

`spectralBound_boundedPullback_iff_probeCosets` assumes that
`g • c = c` for every `c` in the range of `q`. For every
`s : U.algebra` and every real number `ε`, the bound
`x (U.boundedPullback a s - s) ≤ ε` at all points `x` of the spectrum
of `U.algebra` is equivalent to the following: for every `d` in the
range of `q` and every point `y` of the spectrum of the algebra of
`clopenFiberChart q d`, the value of `y` on the difference of
`probeCosetPullback` applied to the restriction of `s` and the
restriction of `s` is at most `ε`. No sign condition on `ε` is assumed.
The proof applies `spectralBound_clopen_iff` to each fibre and uses
that every point lies in the fibre of its own label.

## Scope

The restriction square and the stabilization of the labels in the
range of `q` are hypotheses. The module does not produce the arrow `a`
from `g`, and it does not show that elements of `G` near the identity
fix the labels; for an open subgroup `H` of a topological group `G`
that statement is `eventually_probeCosetCorrections` of
`SemilinearInducedProbePartition`. The module does not identify the clopen pieces with probes
of the copies of `X`, and it does not state the function test
`IsNearIdentity` for the induced action.

## Source

The induced space is that of V. G. Berkovich, *Étale equivariant
sheaves on p-adic analytic spaces* (unfinished manuscript, 1995–1996),
Construction 1.1.2, p. 2: the disjoint union of copies `X_i` of `X`
indexed by `G/H`, on which `g` with `g g_i = g_j h` acts on `X_i` by
`f_j h f_i⁻¹`. The function bounds `ρ(σ*f − f) ≤ t` on compact analytic
domains that define the topology of the automorphism group are in
§1.1, pp. 1–2 of the manuscript. Berkovich asserts that the induced
space is a `G`-space and gives no argument for continuity; the
reduction of a spectral bound to the clopen coset pieces proved here
is derived and is not stated in the manuscript.
