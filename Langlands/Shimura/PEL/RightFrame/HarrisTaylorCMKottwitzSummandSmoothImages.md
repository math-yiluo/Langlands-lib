# Smooth images at finite level

The compact-finite part of a finite-level summand is the tensor product of
the compact-finite real factor and the level multiplicity space. At a fixed
multiplicity vector, tensor evaluation is a bounded real intertwiner from the
real factor into the summand.

`hasMultiplierOneSmoothImages_levelSummand` composes that evaluation with a
bounded matrix-unitary intertwiner into a compact quotient. The smooth-image
property of the irreducible real factor supplies a smooth representative for
each simple tensor. Linearity gives a smooth representative for every
compact-finite vector of the summand.

`exists_levelSummand_orbitRepresentatives` applies the smooth-image
property to the restriction into each matrix unitary orbit. It glues
the representatives to a single continuous representative on the
rational adelic quotient, retaining the smooth matrix-orbit formulas.
