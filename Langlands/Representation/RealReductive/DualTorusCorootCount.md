# Counting fixed dual torus evaluations

Let \(S\) be an integral matrix on a coordinate lattice \(X=\mathbb Z^\iota\).
`fixedDualTorus S` consists of the dual points fixed under pullback along
\(S\). For a finite family \(a_j\) with \(Sa_j=-a_j\),
`torusCorootClassSpan S a` is the span of their classes in \(X/(1-S)X\).
The theorem `card_fixedDualTorusCorootEvaluation_range` identifies its order with
the number of simultaneous evaluations \((a_j(d))_j\) for \(d\) in the fixed
dual torus.

Each class \([a_j]\) has double zero, so coefficients \(0\) and \(1\) suffice
to enumerate the span. Evaluating a fixed dual point defines a character on the
quotient and then on the class span. The separation theorem in
`DualTorusDifferenceLattice` makes the annihilator of the resulting character
subgroup trivial. Finite abelian duality therefore identifies that subgroup
with the whole character group. A character is determined by its values on
the generating classes, and the character group has the same order as the
class span.

This is the finite lattice part of the counting argument in Shelstad,
*Orbital integrals, endoscopic groups and L-indistinguishability for real groups*
(1983), §3.7, printed p. 3.22. There the evaluation kernel is the intersection
of the kernels of the coroots, as described in Corollary 5.4.8 of Shelstad,
*L-indistinguishability for real groups* (1982).
