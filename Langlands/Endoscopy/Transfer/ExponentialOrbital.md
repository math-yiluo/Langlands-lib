# Orbital integrals on an exponential neighborhood

`Exponential.ExponentialOrbitalStatement` compares ordinary group tests and Lie
algebra tests over a nonarchimedean local field of characteristic zero. Its
purpose is to pass between the raw quotient integrals of `Transfer.Orbital`
and `Langlands.Endoscopy.ActionOrbital` at the identity.

A `Chart` is a conjugation-equivariant homeomorphism from a clopen invariant
neighborhood of zero onto a clopen neighborhood of the identity. Its graph
satisfies `Weighted.IsLieExponential` from `Weighted.LocalExponential`, the
matrix series formula in every algebraic representation. The statement takes
this chart as input. It makes no assertion about the radius of convergence or
the existence of charts for particular groups.

* For a source with trivial character every group test pulls back to a
  Schwartz–Bruhat test supported in the Lie chart. At a regular group element
  in the chart its full rational centralizer agrees with the stabilizer of its
  logarithm. The two orbital integrals agree for the same quotient measure.
* On the target, `Lift` specifies an open invariant neighborhood $W$ of the
  identity upstairs projecting onto the group chart downstairs. A central
  translate $cW$ may meet $W$ only if $\chi(c)=1$. Every Lie test lifts to a
  locally constant function upstairs with inverse central character and compact
  support modulo the center of the extension. On $W$ its value is the Lie test
  evaluated at the logarithm of the projection. Its nonzero locus projects
  into the group chart. At regular lifts in $W$ the integral agrees with the
  Lie integral when the neutral subgroup used downstairs equals the full
  rational centralizer and the quotient measures agree.

These are direct consequences of restriction and extension of test functions,
the central character law of `SimultaneousTransfer.Auxiliary.testSpace`, and
equivariance. The overlap condition makes central translation of the local
formula single valued. In both comparisons `HEq` expresses equality of measures
whose quotient types agree by the subgroup identification. Integration uses
the same cosets with representatives $g$ and Lie orbit points $g^{-1}\cdot X$,
so there is no change of variables in the ambient additive measure. The
normalizing discriminants and the comparison of transfer factors are separate.
