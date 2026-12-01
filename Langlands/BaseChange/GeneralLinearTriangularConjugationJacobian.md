# The triangular conjugation Jacobian

Let `F` be a nonarchimedean local field. Fix compact subsets of a rational
maximal torus of `GL_n(F)`, its upper triangular subgroup, and the group of
conjugators. For a point `(t,p,k)` in these sets, the square triangular
conjugation chart takes `(p,k)` to the matrix `p k⁻¹ t k` together with
selected entries of `k`. `generalLinearTriangularConjugationJacobian`
proves that the retained entries can be chosen so that `√|D(t)|` is at
most a fixed positive constant times the absolute Jacobian determinant.
The constant is uniform on the three compact sets. Absolute values are
residue-normalized.

Write `a = k⁻¹ t k`. Precompose the differential by left multiplication
by `p` on its upper triangular matrix direction and postcompose its
matrix output by `X ↦ p⁻¹ X a⁻¹`. The two linear changes preserve the
conjugator input and the retained entries of its output. The resulting
matrix component is `Y + (Ad(a) − 1)(k⁻¹ X)` for upper triangular `Y` and
raw conjugator direction `X`. In the coordinates ordered by upper
entries, selected columns and complementary entries, this linear map
has a block upper triangular matrix. The diagonal blocks are the
identity on the upper entries, the raw lower-row adjoint minor, and the
identity on the complement. Applying the determinant formula for block
upper triangular matrices twice gives the minor determinant.

The determinants of the input and output changes are the determinants
of the corresponding linear maps on upper triangular matrices and on
all matrices. They are continuous in the parameters, which range over
compact sets. Multiplicativity of determinants and the raw adjoint
minor estimate give the uniform bound for the chart differential.

This is a quantitative square-coordinate calculation for the triangular
multiplication and conjugation map in Harish-Chandra, *A submersion
principle and its applications* (1981), §3, printed p. 97. The averaging
argument uses the map in §4, printed pp. 98–99, and in Theorem 4 of §5,
printed pp. 101–102. The discriminant is the ordinary group discriminant
from Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group* (1991), printed p. 105.
