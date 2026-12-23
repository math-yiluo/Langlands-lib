# Opposite induction with chosen models of the inducing duals

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, uses Theorem B.2.3(5) in §B.3 to identify
the dual of an induced representation. In the proof of Corollary B.3.3 one
also needs to follow a map induced by a map on the Levi. The following
categorical constructions account for choices of models in this step.

Write \(I,J\) for induction from the parabolic and its opposite, respectively,
and \(D,D_L\) for the two covariant duality functors. Assume a natural
isomorphism \(N:DI\cong JD_L\). For example, on the full finite-length
categories one can take `OppositeParabolicData.oppositeInductionActionIso`
given `RationalAubertOppositeInductionStatement`.

For isomorphisms \(a:Y_t\cong IX\) and \(u:D_LX\cong\tau_w\),
`inducedDualModelIso` is the composite
\[
 D Y_t \xrightarrow{D a} D I X \xrightarrow{N_X} J D_L X
   \xrightarrow{J u} J\tau_w .
\]
Allow independent choices \(b:Z_t\cong IY\) and \(v:D_LY\cong\tau\) at the
other end. If \(bE=I(f)a\), then `dualMap_inducedDualModelIso` identifies
the transported image of \(E\) with \(J(vD_L(f)u^{-1})\). Lean applies
\(D\) to this square and uses naturality of \(N\) at \(f\), then cancels
the two isomorphisms at the source.

If the target already has an identification \(\iota_Z:D Z_t\cong Z_c\),
`inducedDualTargetIso` defines \(\mu:Z_c\cong J\tau\) by first using
\(\iota_Z^{-1}\). Cancelling this pair gives `dualMap_inducedDualTargetIso`,
the equation `AubertPiece.dualE` with the piece's induction functor equal
to \(J\) and its Levi map equal to `dualMap DL u v f`. This calculation
requires no proportionality assertion for intertwining operators.
