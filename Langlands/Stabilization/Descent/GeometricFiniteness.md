# Finiteness of the stable geometric expansion

`System.GeometricFinitenessStatement` gives the compact and pointwise
assertions of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VI.5.9 (p. 704), conditional on geometric
inputs in the fixed orbital coordinates.

## Compact finiteness

For a quasi-split inner entry and a compact set \(C\) at \(V\), the set
\[
 \{\mathcal O \mid SA(\mathcal O,V)\ne 0,\ \mathcal O\cap C\ne\varnothing\}
\]
is finite. This is assertion (1) in the proof of the lemma. The
assumptions at the inner entries are good levels, separating adelic
invariants as in `ClassFiniteness`, and rational support integral outside
\(V\) for the invariant coefficients. At each step of the endoscopic
recursion `Term.CompactTransfer` requires a local compact set on the
endoscopic space for each compact set on the original space. Every
endoscopic stable class corresponding to a class meeting the original
compact set must meet this new compact set.

## Evaluation on a test

Assume in addition the rational lifting with compatible height diagrams
of `ClassSupport`. Fix an expansion as in `StableGeometric`. The
`WeightedSupport` hypothesis is the class version of the use of VI.4.3
(p. 683) with the compact height set \(\{0\}\). For each Levi and test
it supplies one compact set meeting all classes with a rational
representative of height zero and nonzero weighted term. This includes
the necessary relation of the support of the distribution to its class.

Then for each Levi and each stable test \(f\) only finitely many classes
have nonzero term. The outer Levi index is finite in the expansion.
There is a unique complex-linear functional on the stable test quotient
whose values are `Sgeom`. The support may depend on \(f\). No topology
on the test quotient or continuity conclusion is part of this assertion.
