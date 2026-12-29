# A common marking for positive presentations

Let $U$ be a `MarkedModel` for a chosen positive presentation $p$ of $x$. `CommonMarking U` requires operator descent on every positive presentation $q$ and the word identity

$$
  \operatorname{value}(q,w,f)=\operatorname{distribution}(U.\mathrm{packet},\operatorname{component}_q(w)+s_\psi,f)
$$

on all tests. Here $s_\psi$ is the Arthur shift. The packet is the one constructed from the marking, prior to any identification with the top entry of the packet table.

`CommonMarking.of_reduction` is an internal consequence of `ReductionOperators.lift` for non-tempered $x$. Given descent on $p$, this lift implies descent on each $q$ via `TraceLift.descent` and the word identity via `TraceLift.marked` and `MarkedModel.distribution`. The hypotheses include the action laws, the operators for single removals, split plane absorption, block swaps and reorderings, the catalog assumptions in `RefinementRange`, and ALIR at strictly smaller degree.

`CommonMarking.value` evaluates the word identity at the shifted word of $q$. The two shifts in the action trace cancel in characteristic two, and `shiftedWord_class` gives the required quotient class. Thus the marked distribution for $q$ agrees with that of $U$ for every representative. Applying `packetDetermination` yields `independent`, an occurrence bijection preserving labels and component characters for any marked model of $q$. Given finite irreducible splittings `Lists` at $q$, `realizes` constructs such a model by descent, with the restriction of each character to padded slots equal to the sign of its residual occurrence. `assigned` propagates an identification with the table from $U$ to any such model. These results retain multiplicities.

For a local Weil group, `InductionCatalog.refinement` uses the standard range from `InductionCatalog.consequences`, the given presentations in `LocalSystem`, `TensorCatalog.good_fixed` and injectivity from `TensorCatalog.dual_involutive`. The catalog's Weil identifications composed with the base inclusion have continuous inverses and give `semisimpleParameters_of_weil`. In `LocalSystem.common_marking`, lower ALIR comes from `Below`, and the reflection scalars and action laws give descent at the chosen presentation of length one. The displayed identity uses no same-degree unitarity or character relation.
