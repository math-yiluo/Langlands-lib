# The measured invariant row on orbit generators

`MeasuredRecursionLaws` gives a step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–196, II.1.6, pp. 197–198, and II.1.7 (1), p. 198.
The spectral characterization uses Waldspurger, *La formule des
traces locale tordue*, arXiv:1205.1100v2, §6.4, pp. 132–137,
especially (4), (6) and the proposition on p. 134.

Fix `Twisted.PointFamily` and `PointMeasures` with
`PointMeasures.Presentation`. In these data the modified integral
at a point is the general-position limit from the split rank-one
tests. Convergence and eventual density integrability are required.
The bottom Levi orbital integrals use its own square root
discriminant and its neutral centralizer quotient measures. The
centralizer Haar measures are transported to the ambient
stabilizers. Presentation requires generation on the closure of
the specified support and preservation of the finite relations
among generators by the point forms.

The measured linear extension evaluated at the generator $\gamma_p$
has value `D.value p g f`. For each proper Levi assume the spectral
conditions in `ProperRows`. The three named premises
`PaleyWienerRealizationStatement`, `WeightedCharacterPhiStatement`
and `HeightCoordinatesStatement` belong to `WeightedPadic`. They
give a realization for which the compact map used by restriction
is characterized exactly by `Matches`, preserves a uniform level
in the stated sense and respects affine height multiplication.

For descent assume that the ranges of operators $\delta_y$ span
a space containing the orbital kernel. On each generator and each
$\delta_y f$, require cancellation of the point term by the sum of
the proper terms. Also require that the lower form at $\gamma_p$
vanish on classes with zero component at the image height of $p$
in that Levi. Then the difference descends and gives a row $I$.
For a linear map $U$ between the full dual spaces, agreement with
$I$ on the geometric subspace with both Haar lines is equivalent
to the following identity for every $p,f$ and every tuple of
spectrally matching classes $q_Y$,

$$
 U(\gamma_p)([f]) =
 J_M^G(p,\omega,f) - \sum_{Y\ne G} I_M^Y(\gamma_p,q_Y).
$$

Here $G$ denotes the chosen ambient row. Multiplying $f$ by
$b\circ H_G$ multiplies the value of the row at $\gamma_p$ by
$b(H_G(j(p)))$. The row has a unique extension to almost compact
orbital classes with finite height dependence for each geometric
argument. The result leaves the presentation and cancellation
identities as inputs and makes no assertion about independence of
the maximal compact subgroup.
