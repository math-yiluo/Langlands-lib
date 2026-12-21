# Jacobian for a contracting radical

`ContractingJacobianStatement` gives a sufficient condition for the
unipotent change of variables in `ParabolicChart.Jacobian`. Write $A$ for
the twisted action on the unipotent radical at the representative $p$.
Assume a compact open subgroup is mapped into itself and $A^n u$ tends to
the identity for each $u$. The radical Haar measure is then right invariant,
and the Jacobian parameter at $p$ is $r(p)^{-2}$ with $r$ the chart's
positive half modulus. The Jacobian condition includes all Levi conjugates.

This criterion comes from factoring the chart commutator as
$u\mapsto u^{-1}A(u)$ followed by $A^{-1}$. The first map should preserve
Haar measure by averaging on compact open subgroups exhausted under inverse
iterates. The chart modulus then gives the indicated parameter. This is a
local measure calculation for the parabolic descent used in Xu's Appendix A.
