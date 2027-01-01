# Bounded principal tests in the generic packet induction

`DetectedTableStatement` is a sufficient criterion for the nonarchimedean
induction of AGIKMS, Corollary D.1.3, pp. 180–181. It uses
`TableDetectionStatement` at singletons and the first part of
`OrderedTableStatement` at larger packets. The separation between a
strictly lower range and a specified datum at its boundary implements
the distinction in Remark D.0.1, p. 180.

Work over a nonarchimedean local field of characteristic zero. Fix a
packet table \(B\), a set \(M\) of keys, the connected packets \(X\)
with their presentations and base equalities on \(M\), and one choice
of transfers \(D\) for the whole table. `DetectionInputs` at a tempered
key \(x\) and datum \(v\) asks for the following according to packet size.

* At a singleton, either the connected group is subsingleton or ECR1
  holds at \(x\) and `TableDetection` is available at \(v\). This
  condition includes a base occurrence comparison preserving labels,
  a table chart, a scaled orbital expansion on the connected group,
  outer compatibility in even orthogonal type, and `AtOrbit` with
  Whittaker lattices and individual multiplicity at most one.
  On the projected tests it requires adjoint comparison and matches
  for nonzero twisted traces at arbitrarily high levels. The matches
  come from a fixed finite family with coefficients bounded by a
  constant times the absolute twisted trace.
* For more than one member, require `NormalizedFactors` at \(v\).
  For each nonidentity connected class this selects a sign with
  nonzero image, pure ECR2 for the base packet and `ProductCondition`.
  Both keys lie in \(M\). The product realization and regular tests
  of `TableOrderedInputs` use the original transfer at the base datum
  or the transfer scaled compatibly with the full pairing. These
  include the individual source bound and normalized orbital comparison.

Suppose `DetectionBelow` holds at \(N\), meaning that these inputs
are given for every tempered key of \(M\) of degree strictly below
\(N\), at every datum. Then throughout that range each individual
Whittaker space has dimension at most one, there is a unique generic
member and its pairing is identically one. This part gives the lower
genericity used in the endoscopic argument with no identity at degree
\(N\). The same conclusions at a tempered key of degree \(N\) and a
chosen datum follow upon supplying `DetectionInputs` at that key and
datum alone in addition to the lower hypotheses.
