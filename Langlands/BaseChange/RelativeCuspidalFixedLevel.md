# Fixed levels for the supercuspidal factors of a relative induction

Let \(E\) be a finite extension of \(\mathbf Q_p\) with supplied local-field
topological data. Fix a positive-rank product Levi and a block refinement
of it. `RelativeCuspidalFixedLevelStatement` starts with a compact open
subgroup of the coarse Levi and chooses compact open subgroups in the
refining blocks. For any irreducible cuspidal complex coefficient,
a nonzero coarse fixed vector in a smooth subquotient of its
unnormalized relative induction gives an equivalent normalized tensor
model of that induction whose supercuspidal factors have nonzero fixed
vectors at the chosen levels. The field, cuspidal carrier and visible
carrier universes are independent.

The proof takes the levels from `relativeInducedBlockFixedLevel`. It
uses `relativeCuspidalInductionBlockProducts` to transport the visible
subquotient into a tensor of normalized products and applies fixed-vector
detection to the factors of this model. The equivalence is retained so
that `normalizedBlockProducts_blockSupports` can also compute the exact
supports of the other irreducible constituents of the same induction.
This gives the fixed-level comparison for the discrete-support
finiteness argument of Rogawski, *Trace Paley–Wiener theorem in the
twisted case* (1988), §10, proof of Proposition 10.1 (printed p. 228).
