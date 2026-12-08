# The target refinement for the terminal-block cut

The terminal piece of a source block is the refinement block containing
the coordinate with zero-based index `size - d`. That refinement block
has size `d`, including when the source block is left whole.

The geometric lemma uses the target Levi obtained by conjugating the
source intersection by the minimal Weyl representative. The target
intersection refines the two-block collection shape. Equality of target
block indices is equivalent to equality of source intersection block
indices on inverse images, which gives the conjugation of the two Levis.
For each refinement block in the second target block, the inverse image
of one coordinate has destination label one. It therefore belongs to a
terminal source block. Conjugation preserves that block's size and maps it
to the specified target block.

This is the target block calculation for the common-endpoint split in
Mínguez and Sécherre, *Représentations lisses modulo ℓ de GL(m,D)*, §7.3.3,
pp. 853–854, using the source and target intersections of Kaplan, Lapid
and Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*,
Proposition 5.7, p. 1071.
