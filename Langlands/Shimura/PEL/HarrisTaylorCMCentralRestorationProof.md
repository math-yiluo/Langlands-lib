# Restoring the split central direction in Harris relative cohomology

`harrisCentralCohomologyRestoration` proves
`HarrisCentralCohomologyRestorationStatement`. It combines
`harrisPair_isCompatible` and `harrisUnitaryStabilizerPair_isCompatible`
with the module and unitarity results for the actual central twists.
The remaining conclusion is that a nonzero norm-one tensor-cohomology
class in degree \(i\) gives nonzero cohomology in the same degree for
one of the inverse central weight twists.

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed. (2000), I.5.1, printed
p. 16, gives the equivariant exterior cochain model for the compact
pair. The Library implements relative cochains as alternating maps on
the Lie algebra that vanish on arguments in the stabilizer Lie algebra
and satisfy the infinitesimal and group equivariance equations. The
proof uses these equations for the actual Harris pairs. In particular,
the scalar line lies in the stabilizer Lie algebra and its removal
identifies the Lie quotients used by the alternating maps.

Write \(e_m\) for the projection onto the coefficient weight space
\(W_m\) in the supplied internal direct sum. The projectors commute
with the group and Lie actions that preserve the weights. For the
extension in weight \(m\), the cochain map sends \(z\) to
\[
  (x_1,\ldots,x_q)\ \longmapsto\
    (1_V\otimes e_m)\,z(p_L x_1,\ldots,p_L x_q).
\]
The decomposition \(k=r(k)\,\iota_K(p_K k)\) inserts the scalar
\(r(k)^m\) on the projected coefficients, which cancels
\(r(k)^{-m}\) on \(V\). On Lie vectors \((c,X)\) the two central
contributions are \(mc/2\) and \(-mc/2\). Thus the tensor projector
intertwines the actions through the actual group and Lie projections.
Preservation of the stabilizer Lie algebra and of the adjoint actions
then gives the relative cochain conditions. Commutation with the
Chevalley–Eilenberg differential follows term by term from the Lie
action identity and preservation of brackets.

The resulting maps send cocycles and coboundaries to cocycles and
coboundaries, so they descend to the cohomology quotients. The proof
also defines restriction along the norm-one inclusions, where the
twisted actions agree with the original actions. Restricting after the
weight-\(m\) extension is the tensor projector on cocycle values because
\(p_L\iota_L\) is the identity. Finite-dimensionality of \(W\) makes the
support of the internal direct sum finite, and the sum of these
composites is the identity on norm-one cohomology. A nonzero class has a
nonzero composite for at least one weight. Its image under the extension
for that weight gives the required nonvanishing.

The nonvanishing argument uses the weight decomposition hypothesis
`HasHarrisCentralWeightDecomposition` and finite-dimensionality of the
coefficients. It does not use the differential hypothesis
`IsHarrisDifferential` of the statement.
