# From geometric stabilization to invariant weighted characters

`GeometricStabilizationStatement` states the induction argument in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.5(i), pp. 1195–1196. Fix an elliptic endoscopic datum $M'$ of
$\tilde M$, a stable representation of $M'$ and its transfer, a regular
spectral parameter and a height. The comparison is made at an arbitrary
compact orbital class $f$ on $\tilde G$.

## The induction step

`SpectralComparison` uses `LocalComparison` of `TraceTransfer` for the
interval of Levis containing $\tilde M$. Its field `J` gives the ordinary
non-invariant character evaluations. The ordinary recursion on orbital
classes is the single-group input of X.4.2. `expands` is the X.4.3 compact
expansion in each endoscopic group. `stable` means that the invariant
stable character at each intermediate translate factors through the stable
projection. These are spectral inputs. `comparison` is the geometric
compact theta comparison of VIII–IX conditional on geometric stabilization
for the interval.

Write $x_L={}^c\theta_L^G(f)$. Under that geometric stabilization the
statement gives both expansions on these same arguments,

$$
 {}^c I_{M'}^{G,\mathcal E}(f)=\sum_L I_{M'}^{L,\mathcal E}(x_L),
 \qquad {}^c I_M^G(f)=\sum_L I_M^L(x_L).
$$

The summands are `endoscopic l` and `ordinary l`. Once all proper terms
agree, equality of the compact characters is equivalent to equality of
the invariant terms at the top. In particular the correction term from
X.4.4 disappears even at the bottom Levi.

## Compact descent and induction

`Reduction` gives the two compact descent formulas used to reduce (1)
to tempered inducing traces. On each side the formula is a finite linear
combination of integrals over height fibres of the corresponding
`TraceContour` coefficients. The common indices, scalars, measures and
inducing data encode the matching descent formulas, including the
linear decomposition into induced terms. A singleton with unit mass
represents a term without a further height integration. `Reduction` takes
these two single-side identities as inputs. It does not require equality
of the two compact characters or of their inducing coefficients. In the
application one uses convergent descent formulas and regular contours.
Equality passes through the integrals by pointwise equality, so the
implication also holds for Lean's total integral without extra bounds.

`LeviComparisons` organizes all the resulting comparisons, allowing a
different interval and test at each index. Each proper summand is realized
on both sides by the top evaluation in a comparison of smaller rank, for
example smaller ambient dimension. `Stabilized` asks for the geometric
hypotheses at these indices and on their inducing contours. These are the
instances of the hypotheses of X.3.5 and X.4.5(i) used in the argument.
The conclusion is invariant spectral stabilization at every index. For
any representative of $f$ the statement also gives the equality directly
on its image in the almost compact quotient, via the diagonal formula for
compact theta. The representation-theoretic descent inputs and the
geometric matching implication remain explicit throughout.
