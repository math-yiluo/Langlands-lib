# The p-adic weighted character and the map to almost compact classes

`RationalApplicationStatement` states the application to a rational twisted
Levi `L : SourceLevi X M` over a characteristic zero nonarchimedean local
field. The ambient character is unitary as in MW II.1.1. In the case of
trivial restriction to the fixed Levi center the spectral construction
is that of Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §§2.5 and 6.4.
The character on the Levi is the restriction of the ambient one. The
twisted spaces use rational origins. In formulas write $G$ for the ambient
acting group and $M$ for the Levi.

## Existence and choices

The statement gives `HasLatticeCoordinates` on both spaces and existence
of a `Weighted.SpectralFrame` on the Levi. For **every** such frame $S$
its standard lattice is full, and there exist a Euclidean chamber system
$C$ compatible with a collection of inducing orbits and a solution $H$
satisfying all the laws below. In particular this existence assertion
requires no spectral model, family of intertwining operators, descent
identities or Paley–Wiener surjectivity as hypotheses.

For fixed $S$ and any compatible rational chamber system $C$, the type
`Rational.Solution S C` is inhabited and subsingleton, and every solution
satisfies the laws. `Rational.Compatible` means that one can choose trace
orbits with the same $C$ in their descent geometry. Uniqueness is for
these fixed coordinates and chambers, including the relative Euclidean
metric and common compact subgroup.

## Characters and maps

The two components are the family $J$ characterized by
`RationalChambers.IsWeightedFamily` and the linear map
`H.weightedCharacterPhiAc` characterized by `IsRationalPhi`.
Thus $J(\tau,s)$ is the trace of the weight on normalized induction
times the integrated twisted operator, with the ambient source Haar
measure. The weight is specified by the continued standard intertwining
families on open fixed spaces, with the half-shift of §2.7. For a compact
smooth test $f$, `H.weightedCharacter τ y f` is
$$
 J_{\tilde M}^{\tilde G}(\tau,y,f)=
 \int \chi_{-e(y)}(s) J(\tau,s)(f)\,d\sigma(s),
$$
where $e=S.e$ and $\sigma=S.\sigma$ is probability Haar on the imaginary
torus. The coordinate $y$ belongs to the original twisted Levi height
image. The character laws include smoothness in $s$, rapid decay of the
coefficients, summable inversion, ambient equivariance and the cutoff
identity of §6.4 (6). In particular a coefficient vanishes if the support
of the test misses its projected height.

The domain of `H.weightedCharacterPhiAc` is `HeightChart.ac` for the
ambient twisted height. The codomain is `(Weighted.sourceChart M).almost.Q`,
the quotient by the regular orbital kernel. This is the convention of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.6, pp. 197–198. The almost compact tests have a single
compact open level and compact support after every finite height cutoff.
`H.weightedCharacterAc` takes the above integral on the slice at the
projected height, using `Weighted.leviHeight` including the translation
by the Levi origin. This agrees with `H.weightedCharacter` on compact
tests. For every representative $\phi$ of the output class the identity
is
$$
 \operatorname{tr}_{\tau}(\phi|_y)=J_{\tilde M}^{\tilde G}(\tau,y,f)
$$
with the right side extended by this slice prescription. The notation
$\phi|_y$ denotes the test equal to $\phi$ at height $y$ and zero elsewhere.
This is the ordinary coefficient of §6.4 (4), with the Levi Haar measure.
The restriction `H.weightedCharacterPhi` to compact smooth tests is the
unique linear map satisfying the compact version of the same identity.

## Further laws and mathematical origin

`Rational.Solution.Laws` includes `RationalPhiLaws` for the unique almost
compact map. These give uniform levels, independence of compact realizations
of finite localizations, the ambient height multiplier on regular orbital
evaluations and independence of a cutoff equal to one at the required
height, as in §6.4 (9)–(10). There also exist trace orbits and a model
on their virtual trace space realizing `SpectralInput`. Its `smallSpectrum`
satisfies `Weighted.LeviSpectrum.Conditions`. The relation `Matches` is
exactly equality with the output of `H.weightedCharacterPhi`, and every
map `phi` selected by that spectrum agrees with it.

The derivation uses the height and measure choices in `RationalHeights`,
the simultaneous geometry of `DescentGeometry`, and the weighted trace
construction of `RationalWeightedCharacter`. The model of `RationalModel`
combines the level complement of §§6.1–6.2 with the series obtained by
§5.4 (iv) and §6.4 (8). Using ambient equivariance and the dual projection,
`RationalPhi` gives the solution on the original quotient and its laws.
`SpectrumComparison` then gives the small spectrum assertion. Uniqueness
of the weighted family followed by uniqueness of the almost compact map
explains uniqueness of the pair. This module specifies the application
and does not prove it.

When the Levi character is nontrivial on the fixed center, the statement
also specifies that the family $J$ and the almost compact map are zero.
`CentralVanishingStatement` gives zero weighted traces and trivial orbital
quotients and trace span. In this case any chamber system supplied by
`RationalChambersStatement` works with an empty set of inducing orbits.
The zero functional on the zero trace space is realized by the zero test
at every level. This supplies the spectral input in the vanishing case,
so the same quotient and comparison arguments apply.
