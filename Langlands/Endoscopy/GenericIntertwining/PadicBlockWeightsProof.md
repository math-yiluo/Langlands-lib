# Identifying the Artin weights of one coroot fibre

`padicBlockWeights` proves `PadicBlockWeightsStatement`, a reduction for the p-adic application of AGIKMS v3, Lemma A.6.1. The archimedean case is separate.

Use `BlockPairs` to identify the given pair up to Weil–Deligne equivalence. `classicalBlockDiagonals` supplies a triangularization of the appropriate parameter at the inverse lift. For a mixed block the two coordinate enumerations and `DifferenceLabels` identify the product index set with the coroot fibre by subtraction. For a signed square, `SquareLabels` gives an enumeration by unordered pairs. Sort the two preimages of each pair in the coordinate order. The uniqueness up to interchange and this order give injectivity, and the repetition rule matches the diagonal condition in `SquareIndex`.

The additivity of the torus evaluation converts the respective ratios and products of diagonal entries to evaluations at those coroots. Apply `padicArtinWeights` to obtain weights of the Artin factor at the original lift. Finally pull the triangular basis back by the Weil–Deligne equivalence. Its intertwining equation preserves every matrix entry.
