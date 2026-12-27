# Smooth coefficients of products in a common parameter

`RegularSystem.SmoothMeromorphic` tests each operator between the fixed
smooth pictures at parameter zero. It requires meromorphy on the common
parameter space with the indicated regular domain for every smooth input
and every continuous linear functional for the smooth topology. The
representations at both ends are those of the given labels.

For a smooth normalization of the root integrals, `Smooth.system`
derives this property from `RootBases.meromorphic_smooth`. Pull back the
coefficients by the source lift's parameter equivalence. The ratio
identities then identify the two descriptions of the target representation
and parameter, and equality of the output functions identifies the maps.
`Smooth.withMultiplier` extends this conclusion to entire scalar factors.

The composite from \(i\) through \(j\) to \(k\) has regular domain
\(U_{ij}\cap U_{jk}\). To see holomorphy, `comp_holomorphic` gives the
two operators independent parameters in the fixed smooth pictures.
For a fixed second operator the functional pulls back continuously through
it, using unitarity at \(j,k\) for continuity of the flat transports.
For a fixed first operator its output is a smooth input to the second.
Hartogs' theorem now gives holomorphy on the diagonal.

`Normalization.Smooth.comp` assumes the integral system laws for the root
integrals. On the further intersection with \(U_{ik}\), the product law
identifies each coefficient with the direct coefficient times the two
entire multipliers. The intersection is open and dense, so this supplies
local denominators. Holomorphy on the full two-factor domain extends the
meromorphic presentation to that domain. This argument needs no scalar
cocycle identity for the added multipliers.
