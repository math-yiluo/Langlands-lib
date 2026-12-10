# The common Levi chart for block reversal

Over a p-adic field with its local-field topology, let \(P\) be a standard
block parabolic. The Tits representative of block reversal is the inverse of
the block-reversal matrix times a diagonal sign. The sign
belongs to the common Levi and normalizes the opposite radical. The
conjugations in `ReverseBlocks` therefore identify the target parabolic and
radical in the common Levi model with the opposite parabolic and radical.

The inverse-reversal geometric orbit is the right translate of the opposite
radical orbit of the identity. The proof uses the Levi times radical
factorization of the target parabolic and cancels its Levi component in the
left quotient by \(P\). The openness result in `PadicReverseOpenOrbitOrdering`
then gives openness of the opposite radical orbit.

The opposite radical meets \(P\) trivially, as follows by conjugating the
upper radical intersection for the reversed shape. In particular the
intersection of the two radicals is trivial. The quotient map from the
opposite radical and its orbit map are both continuous open bijections.
`discretePairOpenCellChart` composes their homeomorphisms to identify the
quotient used in the intertwining integral with the open cell. The chart
provides coordinates for a support-based approach to the simple-pole result of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.4(i), printed pp. 611–612.
