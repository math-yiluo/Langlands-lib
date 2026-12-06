# The identity permutation in archimedean intertwining

For the identity permutation, the Tits representative and every matrix in the
inversion radical are the identity. There are no inversion coordinates, so the
product measure in the standard intertwining integral is the Dirac probability
measure on the empty product. The resulting integral sends each induced
function to itself. `identityPresentation` realizes this map with denominator
one and the constant identity on the compact chart.

Both normalizing products are empty. With a choice of block parameters,
`normalizedHolomorphicAt_one` uses the constant identity presentation at every
point. `normalizedValue_one` uses the integral and the cleared normalization
identity to show that every normalized value is the identity. This also gives
injectivity at every parameter.

The integral calculation specializes `IsIntertwiningIntegral` in
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic` to the empty
coordinate set. For the standard intertwining integral over the unipotent
quotient, see J. Arthur, *Intertwining operators and residues I. Weighted
characters*, J. Funct. Anal. 84 (1989), §1, equation (1.1), printed p. 26.
The map between the induced representations and its scalar normalization are
given in C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), §I.1, printed p. 607. Source ID
`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
