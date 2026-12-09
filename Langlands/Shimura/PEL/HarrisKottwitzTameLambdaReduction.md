# Reduction of the single-place tame transporter

`cmHarrisTameLambdaReduction` sends the full Harris lattice modulo the
\(k\)-th power of the rational coefficient prime to the lattice at \(\lambda\)
modulo the \(k\)-th power of its maximal ideal. The rational prime lies in the
maximal ideal, so the semilinear projection on lattices descends to these
quotients. On a quotient class it applies the lattice projection to a
representative and takes its class at \(\lambda\).

Lifting representatives proves surjectivity and compatibility with the
transitions. The level action intertwines via
`harrisLatticeComponentEquiv_action` and the inclusion of the tame level into
the full level with identity at the hyperspecial factor. The transporter
identity applies `cmHarrisTameLambdaComponent_weightedTransport` to a
representative. The quotient map carries the same reverse weight to the
single-place module. At \(k=r+1\), this module is the \(r\)-th stage of
`successorReductionSystem`.
