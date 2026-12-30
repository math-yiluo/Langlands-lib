# Marking a loop product by a section of the centralizer torsor

This application of `FramedLoopClasses` uses the product of framed torsors
and the point map of a rigidified Picard representation. It works over a
test scheme $W$ of the parameter space. In the loop description of the
Higgs fibre, a change between global torsors $P,Q$ above a local label
$z$ compares the glued torsor $G_z$ with $Q^{-1}\otimes P$.
`transposeChange` takes the underlying arrow of the comparison and uses
the adjunction of tensoring by $Q$ with tensoring by its opposite to
identify it with an arrow $Q\otimes G_z\to P$.

`TorsorCharts` specifies a section of each $G_z$ at the mark, an
identification of frames on a product object with sections of the global
torsor there, comparison coordinates, and a rule for evaluating arrows.
The rule requires the arrow on product objects to carry the prescribed
frames precisely when the transposed comparison carries the product of
the frames on $Q,G_z$ to the frame on $P$.

Under these hypotheses `comparison_iff` translates existence of such a
change into the point identity $[P]=[Q][G_z]$ in the group over $W$.
The proof uses the product formula for the representing map and its
classification of isomorphic objects. The chart bijections recover every
frame, and surjectivity of the representing map gives every global class.
This constructs `TorsorCharts.marking`. The evaluation rule and thinness
of a framed Higgs groupoid are separate geometric issues.
