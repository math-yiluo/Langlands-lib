# Retaining prescribed local orbital integrals in paired blocks

Fix a stable family $L$, Levi directions and an invariant frame. For the parameter $b$ and a reachable row $i$, `StableLieFamily.positiveCoefficients` takes the coefficient of a rational class $c$ to be
\[
  \operatorname{toNNReal}\bigl(dt_c(T_c^+)\bigr)\in\mathbb C,
\]
where $dt_c$ is the centralizer measure of the local family at the restricted parameter. This is the coefficient used in `LieSumData.positiveValue`.

`StableLieFamily.AuxBlocks` supplies integral pinnings and auxiliary measured blocks at the ambient rows and both blocks at rows in proper Levis. The lower blocks can be chosen for the parameter of interest. `AuxBlocks.top` constructs the retained block by `LocalLieFamily.leviBlock` using the given local orbit family, restricted parameter, induced directions, induced frame and the class coefficients above. `AuxBlocks.family` does this at the top of the original interval and takes the specified lower rows elsewhere.

The top admission condition is exactly reachability. Thus `InducedBlockFamily.values_at` at a reachable node selects this top row. Evaluating the retained part and using `LocalLieFamily.leviBlock_value_top` identifies the result with `L.positiveRow b i` in `AuxBlocks.keep`.

For a pair of families, `PairedCut.localBlocks` packages both constructions assuming the individual block restrictions agree on faces. `PairedCut.peels_positive` substitutes the two proved identifications in `PairedCut.Blocks.peels`. Its other hypotheses are the two stable comparisons on the product and auxiliary places and nonvanishing of the bottom auxiliary integral. The result is the peeling input for the positive rows of the given local families.
