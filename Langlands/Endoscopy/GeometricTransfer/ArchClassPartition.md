# Measured transfer over individual semisimple classes

Mœglin–Waldspurger, vol. 1, I.5.7, p. 134 uses the full finite union of
corresponding target classes in each datum. This module derives a way to
compute the transpose on that union from its restrictions to individual
classes in the archimedean setting of I.5.2.

Given `A : C.ClassFiber O U rel` as in `ArchClassFiber`, `A.fibers` uses the
image of the target support $U$ under the target parameter as index set.
For each realized parameter $i$, `piece_class` identifies the semisimple
fiber with the `rel`-class of a representative in $U$, among semisimple
points. This uses the hypothesis that equality of the target parameters
classifies `rel` there. The index set can be empty.

`measuredAssembly` extends a linear isomorphism from a finite product to
an isomorphism after tensoring each term with the same dual Haar line.
It uses the inverse of `TensorProduct.piLeft`, then tensors the given
isomorphism with the identity. The construction needs no basis.
`measuredAssembly_coord` proves compatibility with any Haar coordinate by
writing each term as a pure tensor with the common normalized covector.
Applying this to `TargetFibers.stableSum` gives `A.measuredSum`.

Under the hypotheses of `ClassFiber.transferGeom`, including a continuous
matching map, continuity of the stable orbital functions and density of
the matching rows, `transferPiece` applies `Parameters.measuredOver` to
the singleton target value. Its norm is the specified source parameter.
`transferGeom_sum` proves that the transfer of `A.measuredSum d` is the
sum of these transfers of the individual entries of $d$. In source Haar
coordinates both sides act on an invariant test by summing the entries in
target Haar coordinates evaluated at the transferred test. This formula
uses the same matching map and auxiliary data throughout.
