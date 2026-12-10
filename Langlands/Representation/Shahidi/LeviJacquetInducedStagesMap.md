# Induced maps under identification of the outer factors

`inducingMapsUnderFactorEquiv` composes each inducing map with the inverse of the source factor equivalence and with the target factor equivalence. The factor realizations may lie in different universes. The theorem `inducedBlockMap_zero_factorEquiv` shows that at zero outer twist this change of factor realizations commutes with normalized product induction.

The proof applies `normalizedProductInducedMap_comp` twice. First, the maps removing the zero twists commute with the original factor maps pointwise. Then the source equivalence and its inverse cancel in each transported factor map. The two identities on induced maps give the desired equality after evaluation at the section.

This is the change of factor realizations in the induction-in-stages argument of Shahidi, *On Certain L-Functions*, American Journal of Mathematics 103 (1981), pp. 338–340. The Lean identity follows from functoriality of normalized product induction.
