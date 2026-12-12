# Selected tensor formula for a normalized adjacent star intertwiner

The tensor normalization in Kazhdan and Patterson, *Metaplectic forms*, §II.1, leads to a formula for the conjugate star average of an adjacent normalized intertwining value. The input is a finite sum of selected local tensors with normalized spherical tails. The output is the sum with each selected factor replaced by its local continuation, multiplied by the selected Hecke epsilon factor divided by the additive covolume.

The proof uses `kpAdjacentSelectedProduct` to obtain the holomorphic tensor sum and to compare it with the selected integral. The root character's norm exponent turns the flat strip inequality into the local holomorphy bound. On a right subchamber the given tail factorization supplies the full integral, so `IsKPNormalizedIntertwiningFamily.flatValue_kpSectionAverage_adjacent_selected` gives the formula throughout the strip.
