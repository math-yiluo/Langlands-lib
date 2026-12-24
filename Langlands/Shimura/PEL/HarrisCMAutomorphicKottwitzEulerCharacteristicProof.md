# Euler–Poincaré integrality for Harris automorphic forms

`cmHarrisAutomorphicKottwitzEulerCharacteristic` proves
`CMHarrisAutomorphicKottwitzEulerCharacteristicStatement`. Under its division,
rank and irreducibility hypotheses, the alternating sum of the Hecke
multiplicities at every compact open level is an integer multiple of \(n\).

The proof applies `cmHarrisAutomorphicKottwitzEulerCharacteristicIndexReduction`.
The Hecke form of Matsushima's formula, `cmHarrisAutomorphicMatsushimaHecke`,
expresses the multiplicities in terms of automorphic representations.
For each embedding of the coefficient field into \(\mathbb C\),
`harrisKottwitzPseudoStabilization_fromCovolumes` gives pseudo-stabilization
using `unitarySimilitudeInnerTwistCovolume` and
`similitudeCongruenceVolumeOrderIndependence`. The two real tests supplied by
`KottwitzReal.harrisKottwitzIndexRealTests` have matching stable orbital
integrals. Pseudo-stabilization therefore equates the multiplicity-weighted
sum of integer traces with the corresponding Euler–Poincaré sum divided by
\(n\). The index reduction uses the former sum as the integer witness,
taking zero when the finite representation has no level-fixed vectors.
