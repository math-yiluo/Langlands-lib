# Distinguishing the two spin lifts by trace

`EllipticClifford.regularTrace` is the trace of left multiplication on
the whole complex Clifford algebra. It is cyclic, hence invariant under
conjugation by a unit. At the identity it is the nonzero dimension of
the algebra, which is finite by `cliffordOrthogonalBasis`. The purpose
of this construction is to distinguish the two scalar multiples of a lift
in `EllipticClifford.kernel` and verify the kernel conditions of
`EllipticVector.Data` for the subgroups of `RealEllipticRadical`.

Let the degree function change sign on exchanging the two axes of a plane.
Weight the plane idempotents of `RealEllipticPlaneLift` by the degrees of
the left axes and sum them to form `gradingElement`. The commutator of
this element with a Clifford generator at index \(i\) is \(d(i)\) times
that generator. The idempotents for the other planes commute with it, and
the ordered products on the one relevant plane give the two possible signs.
The commutator is a derivation, so degrees add on products. Cyclicity of
the trace now gives zero trace for every element of positive degree.

Write \(u(g)\) for the Clifford unit of a spin element. Induction by
prepending shears proves
\[
  \operatorname{tr}(x u(g))=\operatorname{tr}(x)
\]
for all homogeneous \(x\) of nonnegative degree and all \(g\) in the generated
subgroup. The extra summand from a shear is a scalar times the expression
with \(x\) replaced by \(x\,\mathrm{blade}(i,j)\). Its degree has increased
by \(d(i)-d(j)>0\), so the induction hypothesis and the vanishing just
proved remove this term. Taking \(x=1\) gives `regularTrace_radical`.

Two lifts of the same matrix differ by a scalar square root of unity.
If each has the trace of the identity then this scalar equals one by
linearity and nonvanishing. In particular `radical_kernel` shows that the
vector representation has trivial kernel on either subgroup.
