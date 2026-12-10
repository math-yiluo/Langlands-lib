# Tempered representations with standard Iwahori fixed vectors

Let \(F\) be a finite extension of \(\mathbb Q_p\). Every irreducible smooth
complex analytically tempered representation of \(\mathrm{GL}_n(F)\) with
\(n>0\) and a nonzero standard Iwahori fixed space is isomorphic to the
normalized parabolic induction of a product of centered Steinberg
representations on the Levi blocks, each twisted by a unitary unramified
determinant character.

The tempered block theorem supplies an actual normalized induction from
irreducible blocks that are square-integrable modulo the center. Transport
to the `LocalFieldData` induction lets `standardIwahoriInducedBlocks` detect
fixed vectors in each block. The square-integrable Steinberg identification
gives isomorphisms with the unramified twists, and functoriality of normalized
induction combines these isomorphisms.
