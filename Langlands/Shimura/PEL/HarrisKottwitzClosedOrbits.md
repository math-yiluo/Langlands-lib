# Closed semisimple orbits on the Harris norm-one section

A common separable annihilating polynomial for the placewise
semisimple matrices makes their orbit under the complex matrix
units closed. Within the fixed similitude level the unitary orbit
is closed by the local correction to a unitary conjugator.
The actual multiplier-one real points lift precisely the placewise
matrix-unitary conjugators, so their orbit is closed in the norm-one
section.

On the section the multiplier takes the two possible values \(1\)
and \(-1\). If the negative fibre is present, the full orbit is the
union of the multiplier-one orbits of the original point and of one
negative-multiplier conjugate. Semisimplicity is preserved by conjugacy
and by central normalization, which gives the closedness assertion
for every normalized semisimple point.

The closed orbital quotient criterion then makes every Harris test
function integrable for the compatible quotient measures of a semisimple
representative.

`harrisKottwitzClosedOrbits` proves `HarrisKottwitzClosedOrbitsStatement`,
which combines `isClosed_normalizedOrbit` with
`integrable_orbitalTest_of_isSemisimple` for every central character, test
function, ambient measure and density scale. These are the convergence
conditions for the ordinary orbital integrals in the stable orbital formula of
R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §3, printed pp. 658–659.
[Original article](https://doi.org/10.1007/BF02100620)
