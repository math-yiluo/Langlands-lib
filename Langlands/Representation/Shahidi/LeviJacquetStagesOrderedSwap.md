# Adjacent stage operators on ordered products

The first swap acts on the pair \(AB\) in \((AB)C\), and the last acts on the pair \(BC\) in \(A(BC)\). The three factors are smooth representations twisted by determinant complex powers. For a fixed additive Haar measure, `FirstPairStagesIsIntegral` and `LastPairStagesIsIntegral` require the inner maps to compute the signed intertwining integrals in their pair and singleton slots.

The maps `firstPairStagesOrderedSwap` and `lastPairStagesOrderedSwap` induce the corresponding ordered pair map with this singleton identity and transport to the ordered target ranks. The theorems `firstPairStagesToNested_inducedBlockMap` and `lastPairStagesToNested_inducedBlockMap` identify these maps with induction of the inner maps followed by rank transport and removal of the zero outer twists.

The proof uses the rank comparison for each induced map and identifies the singleton map by extensionality, using the identity formula for its integral. Congruence then replaces that map by the identity inside the induced operator. This implements the induction in stages used in the multiplication of local coefficients in Shahidi, “On Certain L-Functions,” §3.2.
