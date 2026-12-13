# Naturality of the λ-adic and Betti comparison on the Harris CM tower

`cmHarrisLambdaBettiNaturality` proves `CMHarrisLambdaBettiNaturalityStatement`
at universes `wS` and `wR`. For every complex uniformization under the division
hypothesis, every `λ` above `ℓ` with the stated derived category instances,
and every cohomological degree, the two presheaves on small levels are
isomorphic. On the λ-adic side we forget the Galois action. On the Betti
side we take the product over the copies of the quotient in the
uniformization and extend coefficients from `K` to `K_λ`. Naturality
includes the maps for all small-level transporters.

The proof uses `cmHarrisLambdaBettiNaturality_of_effacement`. To supply
Artin's étale-local effacement, `artinEtaleLocalEffacement_of_constant`
reduces to constant coefficients. The elementary fibration induction
`artinConstantLocalEffacement_of_elementaryFibrations` uses neighborhoods
from `artinElementaryFibrationNeighborhood`, the cohomology rows of an
elementary fibration, and degree-one effacement. Affine Riemann existence
(`affineRiemannExistence`) gives degree-one effacement and converts the
local system rows from `artinElementaryFibrationLocalSystemRows` into
the rows needed for the induction.
