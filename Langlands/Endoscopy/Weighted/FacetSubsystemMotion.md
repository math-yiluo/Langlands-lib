# Motion in a subsystem from the ambient bounds and the subgroup heights

This module reduces `FacetExtensionStatement` from
`Langlands.Endoscopy.Weighted.FacetExtension` to two statements that it
states and does not prove. The reduction is
`facetExtension_of_pieces`. The two new statements separate the input from
buildings from the bookkeeping of rational characters.

## The two statements

Fix a chart `C` for a root set `R` and a chart `M` for `S ⊆ R` over the
same tame grading, related by `C.Restricts M h i` for a morphism `i` from
the group of `M` to the group of `C`. Let `t` be a transport realized by
`C`.

`SubsystemBoundsStatement` adds the hypotheses of the target: the Waldspurger
prime bound for a bound on the rank of the character lattice, and
normalization of `C` by a system of word vectors. Let `v` and `w` be two
solutions of the **ambient** position equations of `t`. Let `m` be a
rational point of the subgroup that carries `v` to `w` in the chart `M`
(`M.Carries v w m`, with both its character heights and its subgroup
bounds). The statement asserts that the image of `m` under `i` moves every
ambient split bound of `C` from `v` to `w`:
$$
X\in\Lambda^C_{w,d}\bigl(\operatorname{Ad}(i(m))\,\cdot\bigr)
\iff X\in\Lambda^C_{v,d}
$$
for every depth `d` and every geometric Lie vector `X` of the ambient group.
This is the reverse direction of the bound clause in `FacetExtensionStatement`.
Its mathematical source is the equivariance of the embedding of the building
of a subgroup of maximal rank into the building of the ambient group. The
embedding is chosen to restrict to the identity on the common apartment of
the shared torus (Bruhat–Tits, *Groupes
réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984); Landvogt,
*Some functorial properties of the Bruhat–Tits building*, J. reine angew.
Math. 518 (2000)). The subgroup bounds and heights place `m v = w` in the
extended building of the subgroup, and equivariance transports this to
the ambient building. The ambient position equations fix the
displacements central in the subgroup that change the omitted root directions.
Waldspurger uses this comparison for the leading centralizer in
*Endoscopie et changement de caractéristique* (preprint), §§5.1–5.2,
pp. 48–50.

`RestrictedHeightStatement` needs only `C.Realizes t` and `C.Restricts M h i`.
Every additive map `δ` from the rational characters of the subgroup to `ℚ`
is realized by a rational direction `c : ToralPoint D ℚ` with three
properties. The roots of `S` vanish on `c`, `c` is fixed by the weight
action of every element of the transport, and `c` evaluates to `δ χ` on the
lattice element `LeviHeight.restrict M.p M.L χ` of each rational character `χ`.
This statement is derived and has no separate literature source. It
expresses the duality between the rational characters of the subgroup,
tensored with `ℚ`, and the Galois-fixed rational cocharacters of its
connected center. Restriction of rational characters to the torus is
injective. A functional on the image extends to the whole lattice, and
averaging it over the finite image of the Galois action and projecting away
from the span of the roots of `S` keeps its values on the image.

## Lemmas

The reduction in `Facet.SubsystemMotion` uses three results from
[FacetLeviInclusion](FacetLeviInclusion.md):

* `Chart.targetMapLinear_geometricAdjoint`: the tangent map `Lie.targetMapLinear i` carries
  the geometric adjoint action of a rational point of the subgroup to that of
  its image. This follows from `SplitExistence.targetMapLinear_adjoint` and the
  compatibility of `AffineWeil.sectionsCoeffEquiv` with morphisms.
* `Chart.Restricts.expand_symm`: in ambient coordinates, the image of a subgroup Lie
  vector has the same toral part and zero coordinates on the roots outside
  `S`. This is the expansion clause of `Chart.Restricts`.
* `Chart.Restricts.splitBound_map_iff`: a subgroup Lie vector satisfies a split bound in
  `M` exactly when its image satisfies the same bound in `C`, since the
  omitted root coordinates vanish.

In `Facet.SubsystemMotion`:

* `bounds_of_map`: if the image of `m` moves all ambient split bounds from `v`
  to `w`, then `m` moves the subgroup split bounds.
* `height_map`: if `m` has the heights `(w - v)` on the restricted characters of
  the subgroup, its image has the heights `(w - v)` on the restricted ambient
  characters. The proof uses `valuationHeight_map` and
  `Chart.Restricts.character`.
* `position_add`: adding a transport-fixed direction to a solution of the
  position equations gives a solution.
* `splitBound_add_iff`: adding a direction on which the roots of `S` vanish
  does not change the split bounds of `M`.
* `eq_zero_of_invariant`: for a chart realizing a transport, a transport-fixed
  direction on which every root of `R` and every restricted rational character
  vanishes is zero. The proof extends the direction to a real functional on
  the rational character space. It then applies `ChartHeight.pinned_invariant`,
  `ChartHeight.functional_eq_zero` and
  `ChartHeight.eq_zero_of_pinnedInvariant` with the largest split subtorus
  from `exists_largestSplitSubtorus`.

## The reduction

`facetExtension_of_pieces` proves `FacetExtensionStatement` from the two
statements.

For the reverse direction, `M.Carries v w m` gives the ambient heights by
`height_map`. It gives the ambient bounds by `SubsystemBoundsStatement`.

For the forward direction, assume that the image of `m` carries `v` to `w` in
`C`. `bounds_of_map` gives the subgroup bounds. For the subgroup heights,
let `δ` be the defect, the valuation height of `m` minus `(w - v)` on the
restricted characters of the subgroup. `RestrictedHeightStatement` gives a
direction `c` realizing `δ`. Then:

1. `w + c` solves the ambient position equations by `position_add`. The point `m`
   carries `v` to `w + c` in `M`: the heights hold by the choice of `c`, and the
   bounds hold by `splitBound_add_iff`.
2. `SubsystemBoundsStatement` at `v` and `w + c` shows that the image of `m`
   moves the ambient bounds from `v` to `w + c`. With the hypothesis at `w`,
   the ambient split bounds at `w + c` and at `w` coincide. By
   `Chart.splitBound_eq_iff` every root of `R` vanishes on `c`.
3. Comparing the ambient heights of the image at `w + c` (from `height_map`)
   with those at `w` shows that `c` vanishes on every restricted ambient
   character.
4. `eq_zero_of_invariant` gives `c = 0`, so `δ = 0`, which is the subgroup
   height condition.
