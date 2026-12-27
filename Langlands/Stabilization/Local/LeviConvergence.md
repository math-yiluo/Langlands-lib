# Isotypic expansion of almost compact Levi spectra

`LeviConvergence.Statement` gives an adelic criterion for the convergence
needed in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.7.2, p. 1230, (3), and X.7.3, pp. 1231–1232,
proposition and (1)–(4). It relates the individual isotypic contributions
to the Fourier transform of the height coefficients using the operators
of X.5.1, pp. 1203–1206, with the correction to the Weyl factor below.

Assume the estimates `HeightDecay`, `IsotypicSeries`, `EllipticSeries`,
`HeightFibre`, `CompactSpectrum` and `LeviSeries` in their `Statement`
forms, and the discrete counts for the quotient and the proper sources.
Let an almost compact test be a pointwise sum of compact tests at one
common left finite level. Their height supports lie in a point-finite
family of measurable sets of uniformly bounded volume. After every power
of each finite family kernel operator `ellipticTest`, assume summability
of the Haar integrals of the height derivative norms through order
$\dim A+1$. The criterion leaves verification of these hypotheses for a
specific epsilon image open.

The conclusion includes `LeviPeak.Absolute` and continuous, integrable
height coefficients. For each isotypic part `entries` sums the traces on
the compact pieces, including multiplicity. The absolute integrals of
these entries are summable over all parts of the quotient. Given any
reference label for assembling the proper terms, the same assertion holds
for each proper regular class.

For that choice, on one conull set the entries on each action are
summable and the frequency function for **every** label is the sum of

* the quotient entries selected by that label, and
* for each regular class $u$ of a proper Levi $L$ in the ambient Levi
  $M$, its selected entries multiplied by `LeviDatum.coefficient`

  $$c(L,u)=w_M(L)^{-1}
    |\det(u-1\mid\mathfrak a_L/\mathfrak a_M)|^{-1},\qquad
    w_M(L)=[N_{M(F)}(L(F)):L(F)].$$

MW p. 1205 prints the factor $w_M(L)$. The reciprocal here follows
from grouping conjugate Levi subgroups in Labesse–Waldspurger,
*La formule des traces tordue d'après le Friday Morning Seminar*,
chapter *Formules explicites*, section *Développement spectral fin*,
proposition `spectrediscret`. The orbit count and the discrepancy are
explained in `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight`.
For the diagonal torus of ordinary $GL_2$, both the Weyl order and the
absolute determinant are two, giving $1/4$ here and $1$ with the printed
factor. The inverse central determinant is already in the normalized
test and is separate from $c(L,u)$.

The reference label fixes the realization of the return operators. The
selection in each summand uses the label being evaluated. The weighted
formula therefore compares the series indexed by individual isotypic
parts with the actual Fourier transform at a specified pair of
infinitesimal and outside Hecke characters.
