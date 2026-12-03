# Automorphy of continued relative Eisenstein series at holomorphic points

`relativeEisensteinHolomorphyAutomorphy` proves
`RelativeEisensteinHolomorphyAutomorphyStatement`. For nested standard parabolics
\(P_L\subseteq P_J\) and an automorphic inducing form, it shows that a continuation \(E\)
agreeing with the relative Eisenstein series on the specified regular region takes
automorphic values on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\) throughout its common
pointwise holomorphy domain \(D\). [Statement](AdelicRelativeEisensteinHolomorphyAutomorphyStatement.md)

The Lean proof applies `relativeEisensteinHolomorphyAutomorphyReduction` to
`parabolicSliceAutomorphyCriterion`. In positive matrix rank, the reduction identifies each
normalized Levi slice with an Eisenstein series for \(P_L\cap M_J\) on the regular region in
the transported parameter. It applies `eisensteinHolomorphyAutomorphy` on \(M_J\), using
the Bernstein–Lapid continuation and the holomorphic growth lift, to obtain automorphy
of each slice at the transported points of \(D\). In matrix rank zero the reduction
uses the fact that the adelic group has only one point.
[Reduction](AdelicRelativeEisensteinHolomorphyAutomorphyReduction.md)
[Holomorphic growth lift](AdelicEisensteinHolomorphicGrowthLift.md)

In the positive-rank case, absolute convergence and the scalar identity principle carry
the finite relations among right \(K\)-translates of the inducing form to \(E(\mu)\) for
\(\mu\in D\). The reduction uses these relations and the slice properties to establish
left invariance, continuity, finite level and \(K_\infty\)-finiteness.
[Reduction](AdelicRelativeEisensteinHolomorphyAutomorphyReduction.md)

The slice criterion is the sufficient direction of Mœglin–Waldspurger I.2.17 in the
Library's formulation. It uses Iwasawa decomposition and the smoothness of the slices
to obtain adelic smoothness. The Harish-Chandra homomorphism and height estimates transfer
central finiteness and moderate growth from the normalized slices to the ambient
function. Together with the properties established by the reduction, these give
automorphy of \(E(\mu)\). [Slice criterion proof](AdelicParabolicSliceAutomorphyProof.md)
