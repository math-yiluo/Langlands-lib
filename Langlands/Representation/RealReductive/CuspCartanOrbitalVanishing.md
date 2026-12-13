# Vanishing of noncompact orbital integrals of cusp forms

Let $G$ be a topologically connected linear real reductive group with a compact
Cartan. For a continuous full group cusp form $f$ in the sense of
`IsFullGroupCuspForm`, `hasVanishingNoncompactOrbitalIntegrals` gives the
vanishing condition used in `ConnectedCartanMomentLocalization`.

## Constant terms and orbital integrals

For a parabolic pair $P$ with nilradical subgroup $N$,
`HasZeroTranslatedConstantTerms` asks that for every Haar measure on $N$
$$
\int_N f(xny)\,dn=0\qquad(x,y\in G).
$$
This is the vanishing clause of cuspidality for a single pair. The definition
uses the total Bochner integral and imposes no separate integrability condition.

Attach a parabolic to the noncompact $\theta$-stable Cartan $\mathfrak h$
using a split-regular element, as in `CartanCuspidalParabolic`. Its split
space is $\mathfrak h\cap\mathfrak p$. If the nilradical were zero, the
Levi and opposite nilradical decomposition of `ParabolicDiscriminant` would
make the Levi Lie algebra all of $\mathfrak g$. The split space would then be
central, hence zero by existence of a compact Cartan. For $X\in\mathfrak h$,
$X^\dagger+X$ lies in that space, forcing $\mathfrak h$ to be compact.
Thus the cusp condition supplies the displayed vanishing for this pair.

At a regular Cartan element, use the Levi coordinates of
`CartanLeviQuotientMeasure` and `CartanLeviOrbitCoordinates`. For fixed Levi
and compact coordinates, conjugation reduces to a two-sided translate of an
inverted nilradical Lang map applied to the inverse variable. Regularity makes
every root character different from one there. The Lang linear map is therefore
injective, so the substitution theorem in `ParabolicNilradicalLangInjective`
applies with positive Jacobian. Inversion preserves nilradical Haar measure.
The resulting nilradical integral vanishes by the translated constant term.

For an integrable orbit function, pull back along the quotient measure formula
and apply Fubini with the nilradical variable innermost. The preceding
vanishing gives zero. Otherwise the total orbital integral is zero by convention.
The proof constructs compatible measures using commutativity of the Cartan in
$⁰G$ and the inclusion of the Levi Cartan in it. The Levi group is of inner type
by `leviGroup_isInnerType` and `adjointTorusCentralizerStatement`.

## Character pairing

On the full slice $⁰G=G$, assume `TemperedCharacterWeightIntegrableStatement`
for the Hilbert universe of an irreducible discrete series with regular
character $\Theta$ and trivial split character. The representation is tempered
and the split component acts trivially. As in `CartanFourierCoefficientAnalytic`,
the Schwartz seminorm with empty derivative words bounds $|f|$ by a multiple
of the weight $\Xi(1+\sigma)^{-r}$ supplied by the estimate. Regular elements
have full Haar measure by `ae_isRegular_of_connected_fullSlice`, giving the
measurability needed for comparison. Thus `integrable_mul_discreteSeriesCharacter`
proves absolute integrability of $f\Theta$.

Combining these results with `integral_mul_regularCharacter_eq_inv_mul_cartanMoment`,
`integral_mul_discreteSeriesCharacter` identifies the global pairing with the
compact Cartan moment divided by the Weyl order for probability Haar measure
on the compact Cartan. The character weight estimate is an input to these
last two results only.
