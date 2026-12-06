# The extremal weight in the Harris summand cochain source

The source of the compact intertwiner description in degree \(q\) is the
tensor product of the tangent exterior power \(\bigwedge^q(\mathfrak g/\mathfrak k)\)
with the dual coefficient. A regular integral diagonal at every real place
defines a circle in the multiplier-one compact subgroup. The exponents at the
distinguished place determine its tangent action. This circle action is
defined for every algebraic coefficient.

The two multiplicity formulas below assume that the coefficient space \(W\)
is finite-dimensional over \(L\) and that the algebraic coefficient is
irreducible after extension to \(\mathbb{C}\) (`IsIrreducibleCoefficient`),
so that the dual Lie module is irreducible. They also assume pairwise distinct
integer exponents within each place. Without irreducibility the formulas fail:
for the trivial representation on \(W = L^2\), every circle acts trivially on
the two-dimensional dual, whose top weight \(0\) then has multiplicity two.

Sorting the exponents in each factor gives the order for the highest-weight
calculation on the dual coefficient. Transporting a highest vector by that
permutation and applying the ordered PBW basis gives a one-dimensional top
eigenspace of the grading operator. The differential formula for the
coefficient circle identifies this eigenspace with the circle weight line.
The weight on this line is the value of the coefficient's highest weight on
the diagonal exponents.

The exterior basis consists of wedge products of tangent circle eigenvectors.
The sum of the positive tangent weights is attained exactly by the wedge of
all positive-weight vectors, in degree \(n-1\). Adding the coefficient weight
to that sum gives a circle weight of multiplicity one in degree \(n-1\) and
multiplicity zero in every other degree. All higher circle weight spaces
vanish.

This is the exterior and tensor highest-weight computation in the proof of
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups*, second edition, II.5.3(b), equation (1) and item (i),
printed p. 41, for an irreducible finite-dimensional coefficient. Sections
II.5.5–5.7 reduce the reductive case with compact centre to that argument.
