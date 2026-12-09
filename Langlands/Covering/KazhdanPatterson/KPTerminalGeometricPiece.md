# Irreducible relative induction from a terminal refinement

`HasKPTerminalRefinementWeakClass` requires the terminal factors of a refined
covered Levi tensor to have a common prescribed weak class. The refinement
cuts off a terminal block of the same width from each source block.

`exists_genuineTensor_terminalBlockGeometricPiece` takes a nonempty source
shape whose blocks each have size at least \(d>0\), with positive total
prefix size after the terminal blocks are removed. The relative Jacquet
module for the resulting source refinement must be a genuine tensor whose
irreducible factors satisfy the terminal class condition. The weak support
of the irreducible ambient induction must have a strictly separated
least-modulus cut. Every entry on both sides of the cut has rank \(d\), and
the least part has one entry per source block, with the modulus of the
terminal class. The theorem assumes `KPProductCalculus` and comparisons
with cochain identically one for shapes of positive total rank.

The theorem gives a target refinement with a cochain-one comparison and a
genuine tensor of irreducible factors. The right block has one factor of
width \(d\) and of the prescribed weak class per source block. The relative
induction of the target tensor to the two-block Levi is irreducible.

The proof uses the minimal Weyl representative that moves the terminal
blocks to the right, and takes its refinement on the target Levi. The right
refinement has the same number of blocks as the source because its sizes
are all the chosen width and sum to the width times the number of source
blocks. The weak classes are transported by the block map.
`exists_genuineTensor_minimalRefinementGeometricPiece` realizes the relative
induction as a subquotient of the two-block Jacquet module of the ambient
induction and uses the least-modulus cut to prove its irreducibility.

The geometric step uses the covered geometric lemma in Kaplan, Lapid and Zou,
*Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, Proposition 5.7, p. 1071. The terminal grouping follows the model
of the common-start calculation of Mínguez and Sécherre, *Représentations
lisses modulo ℓ de GL(m,D)*, §7.3.3, pp. 853–854, which collects the initial
cuspidal factors in the first block. The covered argument selects the
terminal factors in the right block and derives irreducibility by scalar
separation.
