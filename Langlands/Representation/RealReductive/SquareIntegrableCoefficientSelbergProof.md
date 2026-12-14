# The Selberg principle for square-integrable coefficients

The theorem `squareIntegrableCoefficientSelberg` proves
`SquareIntegrableCoefficientSelbergStatement` by supplying the order-zero
estimates `squareIntegrableCoefficientDecay` to
`squareIntegrableCoefficientSelberg_of_decay`. This reduction uses
`constantTermXiEstimate` for the spherical function, regular Cartan conjugacy
and Levi descent, comparison of quotient measures and injectivity of the
linearized nilradical Lang map.

The classical vanishing theorem is Harish-Chandra, *Discrete series for
semisimple Lie groups II* (1966), §33, Theorem 11, printed p. 78. The
constant term route appears in his *Harmonic analysis on real reductive
groups I. The theory of the constant term* (1975), §§17–18, printed
pp. 145–148. The statement page describes the scope of these sources.
The following argument works on the zero group with its given Haar measure.

## From the coefficient to a function

Choose Iwasawa coordinates. Pairing on the left with $x$ gives a continuous
linear functional. Apply `isEnvelopingCenterFiniteFunction_coefficient` to
this functional, the given derived action and the vector $y$. This supplies
smoothness and center finiteness of $f(g)=\langle x,\pi(g)y\rangle$ on the
ambient group. On the zero group, the square-integrability hypothesis gives
finiteness of the weighted seminorms of order zero via the coefficient decay
estimate. Positivity of $\Xi$ and nonnegativity of the Cartan length allow
`HarishChandraSchwartz.norm_le_of_nu` to turn these into `RapidXiDecay`.
The argument requires unitarity only on the maximal compact subgroup.

## Choosing the parabolic

Conjugate $\gamma$ within the zero group to $\delta$ with a fixed Cartan
subalgebra stable under the Cartan involution. By `SelbergCartanTransport`
we may work with arbitrary transported measures, and $\delta$ remains
regular and non-elliptic. It belongs to its fixed Cartan subgroup. This
Cartan cannot be elliptic by the first part of regular Cartan Levi descent.
The second part gives an adapted parabolic and a factorization
$\delta=t\exp Y$ with $t$ in the zero group of the Levi. The split slice
condition in the measure comparison puts $Y$ in the split zero part.
`exists_nonzero_splitZeroPart` gives a nonzero direction $H$ there,
independently of whether $Y$ vanishes.

## Integrating over the orbit

For every $l$ in the zero group of the Levi, $(l^{-1}tl)\exp Y$ is conjugate
to $\delta$ by `levi_conj_split`, hence regular. This gives linear Lang
injectivity at its inverse. Choose Haar measures on the Levi zero group and
the nilradical. The quotient measure comparison expresses the given orbital
measure on the quotient as a scalar multiple of the image of the Haar
product on ${}^0L\times N\times K$. Apply `parabolicOrbitalVanishing` with
these data. Its nilradical integrals vanish by constant term vanishing along
$H$, using the spherical estimate and compact averaging. The argument gives
the Bochner integral identity in the statement and makes no additional
claim about absolute convergence of the orbital integral.
