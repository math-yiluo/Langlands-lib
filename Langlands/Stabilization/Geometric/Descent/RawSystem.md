# Measured systems from ordinary raw coefficients

This module assembles a conditional reduction of the invariant descent sum in Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 11–13, (1.4)–(1.5). Its coefficient inputs concern the measure convention and original coefficients in *A stable trace formula I. General expansions*, §1, pp. 18–19, (1.4), and §2, pp. 27–30, (2.4)–(2.6).

Fix a global central extension over a number field. Assume `DescendantLevelsStatement` and `UnipotentRawProjectionStatement` at the indicated universes. `MeasuredSystem.eventually_ofRaw` obtains a threshold for the finite set of places, uniform in the simultaneous coefficient system and its raw families. For a set beyond this threshold, take any resolved system with raw families, an ambient case belonging to it with the given central kernel, and an admissible invariant basis label. The tests include the archimedean places. Two further inputs are required.

* For an elliptic label outside the unipotent subset, supply the raw projection at that label using the ambient raw function and levels.
* At every bounded representative of every rational class over the semisimple part, supply a `SystemSlice` and `SystemSlice.OrdinaryInputs`. These require finiteness of the local unipotent classes at all completions of the descendant, a basis ratio for some measure at each unipotent tuple in the resulting finite representative lists at the given places, invariance of its raw coefficients for pure unipotent points under central-torus-fixing rational automorphisms with matching orbit measures, and the ordinary pair comparison `OrdinaryDescent`. The latter includes matching measures, ratios and the scalar formula with the same raw functions. The slice itself contains the test and distribution comparisons and membership of the descendant case in the resolved system.

The conclusion supplies a `MeasuredSystem` with the ambient raw function and levels. For every choice of rational representatives downstairs, the product of the fibre weight with its inner sum has finite support and the corresponding rational descent sum is the ambient elliptic coefficient. This conclusion includes admissible labels outside the elliptic subset.

## Construction

`RawSource.unramified` extracts triviality on bounded subgroups outside the specified places. For a unipotent elliptic label, `projection_of_unipotent` locates its component tuple and transfers the projection from the raw source through the common kernel presentation. This accounts for the restriction on the first additional input.

`OrdinaryInputs.raw` obtains hyperspecial intersections by applying the level comparison upstairs, builds the representative lists, extends their orbital ratios to transport under all local lifts, and uses the action of rational lifts on orbit measures to obtain raw conjugation. `MeasuredSystem.ofRaw` uses these results and the simultaneous raw family to construct the measured slices for chosen bounded representatives on the supported fibres.

Finally the induced class number and rational component theorems give the uniform threshold for choosing the bounded representatives. The measured system descent theorem applies the invariant row comparison on the elliptic subset and the vanishing argument off it. Independence of the fibre weight from the choice of rational representative gives the asserted formula. This construction leaves the two statement hypotheses and the indicated coefficient and slice data explicit.
