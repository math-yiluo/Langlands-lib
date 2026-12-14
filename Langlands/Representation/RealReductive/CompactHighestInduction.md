# Reduction of highest weight spaces to irreducible compact submodules

Suppose the ambient group is connected and has a compact Cartan. Let $V$ be
a compact group representation with finite-dimensional orbit spans and a
compatible differential. Choose a positive system and let $E$ be a finite
compact module with irreducible differential and nonzero highest vector $x$
of weight $\nu$. The linear equivalence `compactHighestEvaluation` sends a
compact intertwiner $T:E\to V$ to $T x$ in the compact highest space at
$\nu$. The target representation need not be finite-dimensional.

Differentiating scalar matrix coefficients shows that compact intertwiners
respect the differentials. Hence evaluation lands in the highest space and
its kernel is zero by irreducibility of the source differential.

For surjectivity, `compactHighest_le_of_simple` tests containment in a fixed
linear subspace on highest vectors belonging to finite-dimensional irreducible
summands. Start in the orbit span of the given vector and induct on the
dimension of a finite invariant subspace containing it. In the reducible
case take a proper nonzero subrepresentation and an invariant complement in
the ambient module by compact semisimplicity. Projection commutes with the
differential, so the two components of a highest vector are highest vectors.
The second lies in the intersection of the complement with the original
finite subspace, and both dimensions decrease. An irreducible subrepresentation
has irreducible differential by `IsKTypeDifferential.irreducible_lie`.

Apply the containment test to the image of evaluation. In each irreducible
summand, matching two nonzero highest vectors of the same weight gives an
isomorphism of Lie algebra representations. Composing with inclusion and
using `IsKTypeDifferential.intertwine` produces a compact intertwiner taking
$x$ to the prescribed vector.
