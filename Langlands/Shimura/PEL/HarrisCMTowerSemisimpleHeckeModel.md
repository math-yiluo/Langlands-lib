# The semisimple Hecke model of the Harris CM tower

`cmHarrisTowerSemisimpleHeckeModel` proves the proposition
`CMHarrisTowerSemisimpleHeckeModelStatement` of `HarrisTaylorCMKottwitzHeckeModel`
for the given small level \(U\). The same graded family over the coefficient field
\(K\) works for every place in the comparison. The proof combines the construction in
`HarrisCMTowerSemisimpleHeckeModelReduction` with Artin's comparison theorem in the
form needed for naturality.

## Comparison on the tower

`cmHarrisLambdaBettiNaturality` in
[HarrisCMLambdaBettiNaturalityProof](HarrisCMLambdaBettiNaturalityProof.md) proves the comparison for all complex uniformizations
and all transporters. The argument follows the proof of local effacement used in
`HarrisCMMatsushimaOccurrenceProof`. Affine Riemann existence gives degree-one
effacement for constant coefficients. It also lets `artinElementaryFibrationRows_of_localSystemRows` derive the required
row properties for elementary fibrations from
their local system description. These two facts, together with `artinElementaryFibrationNeighborhood`,
supply the induction `artinConstantLocalEffacement_of_elementaryFibrations` in
positive degrees. Then `artinEtaleLocalEffacement_of_constant` passes to finite
locally constant coefficients. Applying `cmHarrisLambdaBettiNaturality_of_effacement`
uses this vanishing locally to obtain the natural comparison of the level presheaves.

## Model and scalar extension

The final theorem applies `cmHarrisTowerSemisimpleHeckeModel_of_naturality` with
this comparison. Under the division hypothesis, the reduction uses complex
uniformization and takes the ordinary level's fixed vectors in the Betti tower over
\(K\). The comparison commutes with the Hecke action after extending scalars to
\(K_\lambda\), since it respects transporters and scalar extension commutes with
fixed vectors. Semisimplicity descends from the complexified Betti representation
and passes to the fixed vectors. Admissibility and the étale cohomological dimension
bound give finiteness and vanishing above twice a dimension bound for the geometric
level. If there is no prime with the specified derived-category instances, the
comparison condition is empty and the reduction takes the zero family.
