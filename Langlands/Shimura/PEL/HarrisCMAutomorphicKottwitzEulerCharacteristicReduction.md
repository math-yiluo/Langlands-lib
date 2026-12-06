# Kottwitz's Euler–Poincaré integrality from its automorphic inputs

`cmHarrisAutomorphicKottwitzEulerCharacteristicReduction` proves
`CMHarrisAutomorphicKottwitzEulerCharacteristicReductionStatement`. It
derives `CMHarrisAutomorphicKottwitzEulerCharacteristicStatement` from
the Matsushima–Hecke formula, pseudo-stabilization, the discrete-series
packet count and the real test functions, as expressed in the corresponding
four `Statement` declarations.

`harrisKottwitzComponentCount` in `HarrisKottwitzComponentCount` gives
one connected component of \(GG(\mathbb R)/Z(\mathbb R)\) under the rank
alternative.

The reduction gives the integer witness zero when the complexified finite
part has zero \(J\)-fixed vectors, since each Hecke Hom has zero domain.
Otherwise scalar extension gives an irreducible admissible complex finite
part and an irreducible complex coefficient. The real tests supply a
central character, a packet and signed pseudo-coefficients at a Haar
measure on the norm-one slice. Matsushima's formula expresses each Hecke
multiplicity as the weighted sum of relative Lie algebra cohomology
dimensions over a finite automorphic family.

Choose the first signed pseudo-coefficient in the nonempty packet. Its
trace on each member of the automorphic family is the image of an integer
\(z_j\). The packet average has the Euler characteristic divided by
\(m\cdot\mathrm{componentCount}\) as its trace, where \(m\) is the packet
cardinality. Both tests have the same stable orbital values and vanish
off the prescribed infinitesimal character at the fixed central
character. Pseudo-stabilization identifies their weighted trace sums.
The packet count and `harrisKottwitzComponentCount` give
\(m\cdot\mathrm{componentCount}=n\). Interchanging the finite sums and
clearing the nonzero factor \(n\) gives the desired equality over
\(\mathbb C\), then injectivity of the integer cast gives it over
\(\mathbb Z\) with witness \(\sum_j m(\pi_f\otimes P_j)z_j\).

The calculation follows Kottwitz, *On the \(\lambda\)-adic
representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), Lemmas 3.2 and 4.2, pp. 659–661.
