# Exceptional parameters and singleton localization fibres

`GeometricCoefficients.System.Parameters.exceptionalParameters` proves
`ExceptionalParametersStatement`. It uses the fixed-centre description in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.3.3, p. 790 and VII.3.5, p. 792. The particular triplets come from
vol. 1, III.6.2, pp. 379–382, especially cases (2)–(5) on p. 382.
`CentreCompatibility` supplies the properties of the centre in the chosen
coordinates and the realization at $V$ needed below. For the geometric
origin of these hypotheses see III.6.2(3) and the proof of (4).

## Central classes

Suppose two pairs $p,q$ have the same torus parameter $m$ and
$W(m)=W^{\theta^*}$. In `Pair.same_class_at_centre` take the conjugating
Weyl element to be $1$. For each $\sigma$ the correction
$\omega_q(\sigma)\omega_p(\sigma)^{-1}$ belongs to $W(m)$ and gives
exactly the cocycle value required by `Related`. Thus the two pairs have
the same class even when their cocycles differ pointwise.

`FullCentre.finite` chooses for each central class a representative with
$m=[1,e]$. Two classes with the same chosen $e$ coincide by the preceding
argument, so this choice injects the classes into the finite twisted
centre. `CentreCompatibility.finite` applies this argument globally and
at each place. The local exceptional locus embeds into the product of the
finite sets of central classes over the finite set $V$. Outside the
particular case both exceptional loci are empty by definition.

## Localization and rigidity

For an exceptional global pair, each restriction preserves the image of
the centre by hypothesis. Its shift is trivial by `IsRestriction`, so
`Change.galAct` carries Galois invariance to the local torus parameter.
This proves preservation of exceptionality.

For uniqueness, `Pair.mu_of_class_eq` descends the test $p.\mu=m$ to the
quotient whenever every Weyl element fixes $m$. Indeed, for any $w$,
$w(p.\mu)=m$ is equivalent to $p.\mu=m$ since $w$ is a permutation fixing
$m$. The test therefore agrees on related pairs.

`CentreCompatibility.rigid` chooses one infinite place of the number field,
which belongs to $V$ by `Input.arch`. If any global parameter has the same
localization as the exceptional one, apply the test at that place with $m$
the localized central torus parameter. Equality of the local classes forces
equality of the local torus parameters. Injectivity of the restriction on
torus parameters gives global equality of those coordinates. The cocycle
calculation then identifies the global classes. This proves uniqueness in
the whole fibre, with no exceptionality assumption on the second parameter.

## Comparing the coefficients

The two `SumsOn` hypotheses of VII.1.12(i),(ii), vol. 2, pp. 772–774,
express the invariant and endoscopic coefficients of $O$ as sums over
$\{x\mid \operatorname{loc}(x)=\chi_V(O)\}$. Assume the two parameter
coefficients agree off the global exceptional locus. If $\chi_V(O)$ is
nonexceptional, preservation of exceptionality excludes every exceptional
parameter from this fibre. The sums agree term by term, giving VI.5.4 at
$O$ as in VII.3.5(ii), pp. 792–793.

For VII.3.6, pp. 793–794, let $x$ be exceptional. The realization clause
of `CentreCompatibility` supplies $O$ with $x$ in its fibre. Then
$\chi_V(O)$ is exceptional and the fibre is $\{x\}$. Both sums reduce to
their single terms, with no additional multiplicity. The extra premise
`ExceptionalVI54Statement` identifies the class coefficients at $O$, hence
the parameter coefficients at $x$. Together with the assumed equality
elsewhere this proves `VII110iStatement`. The spectral argument for the
class equality is in X.8.5 (1), p. 1247.
