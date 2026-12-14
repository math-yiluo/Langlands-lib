# Haar measure of finite cylinders

This is a measure-theoretic lemma for the finite product formula in `SimilitudeTensorLevel`. Let a topological group have continuous homomorphisms to a family of second countable locally compact groups. Assume each element of a factor lifts with every other coordinate equal to one. Choose a compact open subgroup in each factor.

`similitudeLevelHaar` scales the Haar measure normalized on a compact open set of the ambient group. Its mass there equals the chosen scalar, and it is Haar for a finite nonzero scalar.

`similitudeLevelHaar_cylinder` fixes a finite set of coordinates and assumes the ambient Haar mass of the full subgroup condition equals the product of the selected subgroup volumes. Then the same formula holds with arbitrary measurable sets in those coordinates, keeping the other subgroup conditions.

Restrict the ambient Haar measure to the subgroup satisfying the conditions outside the selected coordinates and push it to the finite product. Induction using independent lifts shows that every translation in the product lifts to the subgroup. Thus the image measure is left invariant. On the compact open rectangle of selected subgroups it has the same positive finite mass as the product of the local Haar measures. Haar uniqueness identifies the two measures. Evaluating their equality on rectangles gives the formula.
