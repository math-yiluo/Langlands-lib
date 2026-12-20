# Normalization for the scalar equation
Specialization of the scalar comparison to the parameters of the corollary.

`MainDiagram.StarNormalizationStatement` applies the two scalar comparisons
of Theorem 6.5.1 to `StarFactors`, the coordinates used for Corollary 6.5.2
in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §6.5. The input `ResidualMatch`
requires conjugate self-duality of the residual A-parameter and the residual
L-parameter and conjugacy of the infinitesimal parameters of their two
L-representations. The self-duality of the full GL block and the trace
measure come from `StarFactors` itself. A missing quadratic lift denotes
ordinary self-duality.

The two parabolic lifts both represent the element of `Reflection` used in
the raw integrals. The root fields at this element, the base-field self-dual
measure, and the common grade-two parameter $T$ are supplied. The maximal
operator uses the residual A-parameter and the refined one uses the
residual Langlands parameter. Their graded multipliers factor on a punctured
neighborhood of zero as required by `MainDiagram.SpecializationStatement`,
with the same nonzero factor `common` and the respective nonzero factors
`mixedA` and `mixedL`. The latter quotient, in that order, equals
`StarFactors.ratio`, the quotient with the conjugate GL block.

The last assertion records the holomorphic extension to the nonzero value
$(-1)^{o_{\mathrm{num}}-o_{\mathrm{den}}}$ from Lemma 1.7.3, where the
orders are those of the two conjugate-block Artin L-functions at one. The
order difference is left unevaluated. This is independent of the arithmetic
calculation in §7. The statement does not derive the residual match from
packet membership or identify the graded model with a particular adjoint
quotient. Those identifications are needed when applying it to classical
parameters. It also leaves the comparison and regularity of operators to
the diagram argument.
