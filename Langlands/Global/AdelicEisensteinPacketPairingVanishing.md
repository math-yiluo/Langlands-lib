# Dense open vanishing of the tested Eisenstein packet pairing

The standard parabolic family supplies a connected reductive group over
a number field and a proper source parabolic. The statement takes the
minimal and source Iwasawa coverages at a maximal compact, a closed matrix
embedding, the smooth archimedean structure and its differential
commutator. It takes the source root presentation with the displayed
monomorphisms, relative Weyl finiteness and splitness assumptions. The
inducing form is square integrable and the test is a logarithmically
square-integrable automorphic form. The pointwise meromorphic
continuation agrees with the defining Eisenstein series at sufficiently
regular parameters and has a holomorphy set containing all imaginary
parameters. The order-zero wave-packet Siegel decay statement is a premise.

For each fixed continuation, test and real linear spectral coordinate
system, `eisensteinPacketPairingVanishing` supplies a single open dense
spectral set. For every smooth compactly supported real coefficient with
topological support there, the pairing at the unit central translate is
absolutely convergent and has integral zero. The packet uses Lebesgue
measure on the real coordinates. The outer integral uses norm-one
rational quotient Haar and evaluates the functions at the chosen coset
representatives.

The proof uses the split-centre-invariant representative of the test
from `normOneInvariantTest` and the relative imaginary packet map from
`eisensteinRelativePacketCalculus`. The latter differentiates under the
spectral integral and preserves the unprojected packet on norm-one.
Its differentiated Siegel decay and the weighted automorphic hypothesis
give the mixed integrable products by `normOneMixedPairingIntegrability`.

A positive Levi ray for the proper-parabolic modulus supplies the
scalar of a continued monic central differential equation. This scalar
is affine in the projected imaginary parameter. Its linear part is
nonzero on the modulus direction because the relative projection
preserves the parabolic modulus. The proof multiplies the equation by
the spectral coefficient and uses differentiation under the integral to
obtain the monic packet identity. `normOneMonicPacketPairing` applies
adjunction on the finite-dimensional central orbit of the normalized
test and gives the open dense vanishing set. The smooth real coefficients
embed as complex coefficients with the same support. Both normalized
factors agree with their original values on the norm-one group, so the
zero integral is the original packet pairing.

This is the dense open consequence of Lemma 7.4 used in the tested
limit of Lemma 7.5 in P. Delorme, *On the spectral theorem of Langlands*,
Advances in Mathematics 426 (2023), 109107, journal pp. 31–32. The modulus
used to select the varying direction comes from the determinant
normalization of \(2\rho_P\) on p. 6.
