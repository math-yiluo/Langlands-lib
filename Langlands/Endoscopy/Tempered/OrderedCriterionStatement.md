# Simultaneous test rows in ordered packet coordinates

`TensorTests` expresses the row conditions in `TablePlace.TensorRows` on
three given spaces. The inputs include their actions and charts, the three
character germs, the two measures and self-dual bicharacters for the coset
integrals, and the matching relation on group tests. The conditions require
tensor rows, both finite coset tests with the inverse distinguished
coefficient, the three dimension formulas, local group matching, a common
contracting square ray with matching rescalings, and isolating slices at
one index. This formulation permits the Lie algebras and their measures
to be specified before constructing the packet models.

`OrderedCriterionStatement` is a conditional reduction for the product
endoscopic group in the character expansion of AGIKMS, Appendix D.4. The
Weil normalization comes from Appendix D.3. Work over a nonarchimedean
local field of characteristic zero with a normed algebraic closure and
continuous inclusion. Fix an ordinary context carrying roots, with
well-defined relative factors and auxiliary group choices on every
diagram. Assume ordinary geometry, compatible kernels for one additive
character, compact normalization on the source and endoscopic group,
ordinary comparison and the identity comparison on the latter, the
orbital Howe and bound statements in universe zero, and an absolute group
factor.

There is one ordinary datum \(E\) with unchanged rows and image and a
common nonzero rescaling of the factors. On small exponential pairs the
group factor times the endoscopic Lie discriminant factor is the new Lie
factor times the source Lie discriminant factor. Geometry, comparison,
homogeneity, finite transversals and cutoffs hold for \(E\).

Use projections exhibiting the endoscopic group as a product of two
connected reductive groups. The Lie identification \(e\) is induced by
the projections. Assume compact normalization of both factors, the
product identity for group Haar measures and preservation of the
pairing. Then \(e\) transports the self-dual measure to the product, and
the quotient of kernel Weil indices is the Fourier transfer factor in
product coordinates. The conclusion supplies convergence and regularity
for the ordinary source and the two factor rows.

The remaining hypotheses specify the componentwise product action,
right invariance of the two Haar measures, exponential charts, normalized
group rows and their ordered matching on supported packet tests. The
connected source coordinates must preserve the Haar measure and action
and agree with the chart on its domain. Choose a matched element over
one row and identify the three germ dimensions with the corresponding
orbit dimensions. Assume the contraction and the three regular slice
conditions there. The target measure for the finite tests must be the
product of the self-dual measures.

Finally assume `WeilData` on the original pairings, the two Kottwitz
identities, and equality of the distinguished slice coefficient with
the normalized nilpotent factor at pairing \(1\). The Fourier transfer
factor in product coordinates times that coefficient is \(1\). There
are corresponding `WeilData` in these coordinates with the same two
canonical forms and epsilon functions, satisfying the same Kottwitz
identities and giving the same coefficient. `TensorTests` holds for the
ordered packet matching relation. Constructing the geometric data,
proving the slice hypotheses and establishing the Kottwitz identities
are separate problems.
