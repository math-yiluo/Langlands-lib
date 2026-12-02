# Affine neighbourhoods of semistable nodes

For a proper semistable curve over a field, `IsOrdinaryDoublePoint.isClosed`
uses the split-node completion to identify the residue field with the base
field. Its residue-field morphism gives a section of the curve's structure
morphism with image the singleton in question. A section is a closed
immersion here because the structure morphism is separated.

Every closed point has a one-dimensional stalk. To prove this, the module
uses the specialization order on the Noetherian underlying space. A closed
point with coheight zero would itself be an irreducible component. A
singleton irreducible component of a Noetherian space is open. Connectedness
would then make the entire space a singleton, contrary to dimension one.
At a smooth closed point the stalk is regular, so its maximal ideal is
principal. The two independent cotangent classes obtained from the
split-node completion rule out this possibility at a node.

Consequently the nodes are the complement of the smooth locus. That
complement is closed, and all its points are closed. Each of its finitely
many irreducible components is the closure of a point and hence a
singleton. On the smooth locus, the dimension calculation at closed points
gives `SmoothOfRelativeDimension 1`.

`SemistableNodeNeighborhood` records an affine open containing a node,
a chart from `IsNodeChart`, and the equality between the basic open of
the sum of the two coordinates and the part of the affine open in the
smooth locus. To construct one inside any given open about the node,
remove all the other nodes, take an affine open through the point, and
apply `IsNodeChart.exists_away_nodeChart` to its localized coordinate
ring. On the resulting principal open the sum is contained in exactly
one prime ideal, the maximal ideal of the node. This explains the
neighbourhood and the open of the affine chart that is used for the
local normalization calculation. The description of the completed node
comes from the Stacks Project, *Algebraic Curves*, Lemma 19.11 (Tag 0CBW).
The construction of the neighbourhood uses the explicit chart relations.
