# Specializing the action determined by generic twisted traces

For the single-piece situation of AGIKMS, arXiv:2410.13504v3, Appendix B,
Proposition B.3.2(2a), there is a distributional way to determine the sign
of a regular comparison. This is an internal deduction from twisted
character separation. It does not assume an equation on a chosen vector
of the comparison.

Let \(K\) have index two, with outside involution \(\epsilon\).
`ComponentFamily.TraceAgreement` compares distributions on \(K\).
For representations \(\sigma,\rho\) of the full group it requires
admissibility on \(K\) and

\[
 \operatorname{tr}(\sigma(f)\sigma(\epsilon)) =
 t\,\operatorname{tr}(\rho(f)\rho(\epsilon))
\]

for every Schwartz–Bruhat test on \(K\), using one Haar measure.
When both restrictions are irreducible, a nonzero connected intertwiner
is an isomorphism. Applying `ECR.TwistedExtension.trace_scale_iff` to
the two actions of \(\epsilon\) shows that this intertwiner carries
\(\sigma(\epsilon)\) to \(t\rho(\epsilon)\). The same equation
holds for the zero map.

`GenericTrace` asks for this distribution identity near zero away
from zero whenever both restrictions are irreducible. The simultaneous
irreducibility points accumulate at zero by the `ComponentFamily`
hypothesis. On them, for a connected comparison \(c_z\),

\[
 \rho_z(\epsilon)c_z\sigma_z(\epsilon)=t c_z .
\]

`outside_of_generic_trace` takes limits after evaluating on a vector
and an algebraic linear functional. Regularity of the comparison and
its conjugate suffices. Involutivity then gives the equation at zero,
without requiring irreducibility or admissibility there.

For \(t=\chi(\epsilon)\) with \(\chi\) trivial on \(K\),
`AubertModel.TerminalComparison.equivOfGenericTrace` promotes the original
linear map to a full equivalence with target \(\chi\otimes\rho_0\).
`DualImages.ofGenericTrace` combines this result with the signed outer
character criterion for each assigned summand in `ComponentAssignment`.
The generic trace computation and the regular deformation are separate
inputs. No continuity of distribution characters in the parameter is used.
