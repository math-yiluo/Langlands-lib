# Full fixers under a chart restriction and in rational Levi subgroups

Let `hl : C.Restricts L s l` be the restriction of a chart `C` of a
reductive group \(G\) to a chart `L` of a closed reductive subgroup
\(l : H \to G\) with the same torus and root set `T ⊆ R` (`FacetRestriction`).
Write \(G(F)_v\) and \(H(F)_v\) for the full fixers `C.fixer v` and
`L.fixer v` of a position \(v\): the rational points of valuation height
zero whose adjoint action preserves every split bound `splitBound v d`
(`Chart.Fixes`, `FacetBase`). This module proves, for every such
restriction and every \(v\), the inclusion

\[
 l^{-1}\bigl(G(F)_v\bigr) \subseteq H(F)_v ,
\]

and it states the opposite inclusion for the Levi subgroup of a rational
parabolic subgroup as `LeviInclusionStatement`, which it does not prove.
Together the two inclusions give `LeviFixesStatement` (`FacetLeviFixes`).

## Statements proved here

* `Chart.targetMapLinear_geometricAdjoint`: for any morphism
  \(l : H \to G\) of the groups of two charts, the map \(dl\) of geometric
  Lie algebras intertwines the geometric adjoint actions,
  \(dl(\operatorname{Ad}(h)X) = \operatorname{Ad}(l(h))\,dl(X)\).
* `Chart.valuationHeight_map`: the valuation height of \(l(h)\) on a
  rational character \(\chi\) of \(G\) is the valuation height of \(h\) on
  the restricted character `characterRestrict l χ`.
* `Chart.fixes_map_of_bounds`: if \(h\) fixes \(v\) for `L` and
  \(\operatorname{Ad}(l(h))\) preserves all split bounds of `C` at \(v\),
  then \(l(h)\) fixes \(v\) for `C`. The height condition comes from the
  previous item.
* `Chart.Restricts.expand_symm`: in the coordinates of `C`, the image
  \(dl(X)\) of a geometric Lie vector \(X\) of \(H\) has the toral
  coordinates of \(X\) and the root coordinates of \(X\) extended by zero
  over `R \ T` (`insertRoots`).
* `Chart.Restricts.splitBound_map_iff`: `C.splitBound v d (dl X) ↔
  L.splitBound v d X`.
* `Chart.Restricts.fixes_of_map`: if \(l(h)\) fixes \(v\) for `C`, then
  \(h\) fixes \(v\) for `L`.

## Proofs

The intertwining property is `SplitExistence.targetMapLinear_adjoint`
applied to the geometric point of \(h\), after identifying the geometric
point of \(l(h)\) with the composite of the geometric point of \(h\) and
\(l\). The height identity unfolds `valuationHeight` and uses
`Plancherel.rationalCharacterValuation_characterRestrict`.

The coordinate formula is the field `Restricts.expand` read through the
inverse of the chart expansion. In `splitBound_map_iff` the toral bounds
are literally the same. A root of `T` has the same coordinate and the same
depth `rootDepth v d` in both charts. A root of `R` outside `T` has
coordinate zero, whose valuation is \(\top\), so its bound holds.

For `fixes_of_map`, the split bounds of an arbitrary geometric Lie vector
\(X\) of \(H\) are those of \(dl(X)\) in `C`, and by the intertwining
property \(\operatorname{Ad}(h)X\) maps to \(\operatorname{Ad}(l(h))\,dl(X)\).
So the bound condition for \(h\) is an instance of the bound condition for
\(l(h)\). For the height, `Restricts.closed` makes \(l\) a closed
immersion, so the map of rational points is a closed embedding
(`isClosedEmbedding_rationalPointMap`). The full fixer `C.fixer v` is
compact (`FixerTopology.isCompact_fixer` with
`BruhatTits.RationalPoints.adjointEntryBoundedness`). Its preimage is
therefore a compact subgroup of \(H(F)\). It lies in the common kernel of
the norms of rational characters
(`Plancherel.compactSubgroup_le_rationalCommonNormKernel`), which is the
condition of zero valuation height (`FixerTopology.valuationHeight_eq_zero_iff`).

## The opposite inclusion for Levi subgroups

`LeviInclusionStatement` has the hypotheses of `LeviBaseStatement`
(`FacetLeviBase`), with an arbitrary position \(v\) of the transport in
place of the special position: the Waldspurger bound on the residue
characteristic and the character rank, a realized transport, normalization
by a system of words, a chart restriction `C.Restricts L s l`, and a
factorization \(l = p \circ j\) with \(p\) a parabolic subgroup and \(j\)
a rational Levi subgroup of it. Its conclusion is \(H(F)_v \subseteq
l^{-1}(G(F)_v)\).

Mathematically this is the inclusion \(L(F)_v \subseteq G(F)_v\) of
Bruhat–Tits theory for a Levi subgroup \(L\) containing the torus of the
apartment. The extended building of \(L\) embeds \(L(F)\)-equivariantly in
the extended building of \(G\), as the identity on the common apartment.
An element of \(L(F)\) of valuation height zero that fixes the image of
\(v\) in the reduced building of \(L\) therefore fixes \(v\) in the building
of \(G\). In the chart language the height part is
`Chart.valuationHeight_map`. The content is that \(\operatorname{Ad}(l(h))\)
also preserves the bounds on the root lines of `R \ T`, which the chart of
\(H\) does not see.

* `leviFixes_of_leviInclusion` derives `LeviFixesStatement` from
  `LeviInclusionStatement`. An inherited realization `Y` supplies the
  realized transport (`Y.realizes`) and the normalization (`Y.words`). A
  parabolic `J` supplies the chart restriction (`J.restricts`) and the
  parabolic factorization of `J.l` (the fields `P`, `p`, `l`, `parabolic`,
  `levi` and `inclusion` of `J.Q`). The opposite direction is
  `Chart.Restricts.fixes_of_map`.
* `leviInclusion_of_facetExtension` derives `LeviInclusionStatement` from
  `FacetExtensionStatement` (`FacetExtension`). It takes the two positions
  equal and uses `Chart.carries_self_iff`: carrying \(v\) to \(v\) is fixing
  \(v\). That statement covers every subsystem chart restriction, and the
  parabolic hypothesis is not used.

## Use

The equality \(L(F) \cap G(F)_v = L(F)_v\) is used in Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, §5.3(3)–(9), as described in `FacetLeviFixes`.
