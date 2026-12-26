# Schwartz representatives in the projected Levi lattice

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.4, pp. 975–978, construct an almost compact class by
the identity (1) and deduce the spectral properties (6) and (7) from
VIII.1.8 and VIII.3.6. The notion of rapid decay is that of VIII.1.7.
`TwistedSchwartzStatement` gives this last deduction for the normalized
twisted orbital chart in the height coordinates of a split Levi torus.

The statement assumes `TwistedLatticeStatement`, its projected lattice
and rational density premises, the orbital quotient theorem, the change
of height theorem and `EpsilonSchwartz.RealizedStatement`. For a
nonarchimedean source $M$ of characteristic zero with the root and
`LeviTorus` data, take the projection of the local logarithm to the
real Levi space. The statement gives an additive identification $e$
of the source heights with the projected image, compatible at every
rational point, and an associated change of tests and classes.
`SpectralConclusion` holds for every `HeightChange` $T$ over this $e$.

Fix the ambient space, triplet, Levi embedding, weighted comparison
inputs and parameter coordinates. Assume `Epsilon.Realizes` for the
map `Twisted.epsilon` with comparison class $\theta_O-\theta_E$.
Here $\theta_O$ and $\theta_E$ are the ordinary and endoscopic compact
theta maps in the application. Their difference uses the order derived
from the link formulas in `WeightedDifference`. The display after
VIII.4.4(5) on p. 977 has the opposite sign. The spectral deduction
works for either order by interchanging the two inputs. The weighted
defect in (1) is always endoscopic minus ordinary.

For any $f$ in `tests`, choose a family $\pi$ of linear forms on the
compact orbital quotient and a family of coroot vectors. Suppose
$T(\theta_O f)$ and $T(\theta_E f)$ have `HasSpectrum` for these data.
Then $T(\epsilon_{\tilde M} f)$ has it both for $\pi$ and for its
complex span. Moreover the original class has a representative $\varphi$
whose image under the test equivalence is a Schwartz representative
for the span. The function on rational points is unchanged. It is
bi-invariant under a compact open subgroup, gives the prescribed
weighted difference at every common strongly regular index and has
rapidly decreasing height coefficients for each form in the span.
Its spectral series for each such form is the imaginary restriction
of a coroot-rational function.

For the tempered application the family must span the required
tempered forms, and the spectral hypotheses on the comparison classes
must hold for those inputs. The statement keeps these choices explicit.
