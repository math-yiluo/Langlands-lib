# Compact-uniform square integrability from Fréchet Eisenstein continuation

`localTruncatedEisensteinFamilyLocallyUniformL2_of_continuation` derives
the locally uniform \(L^2\) proposition from Fréchet-valued meromorphic
continuation for single inducing forms.

The proof transfers the inducing forms to a positive-size closed matrix
realization and identifies the supplied smooth dimension with the
canonical one. It then uses `exists_compactGrowthLift_standardEisensteinFamily`
to lift the finite combination continuously to one weighted Fréchet space
on the compact set \(C\). This lift includes the points where poles of the
summands cancel. Applying `compactGrowthFamilyNormOne` to the compact image
of the lift gives one compact open finite level and uniform weighted
derivative estimates on \(G(\mathbb A)^1\).

For a compact \(U\) of real coordinates and a parameter map \(\phi\), the
linear functional \(y\mapsto \beta(\phi y)\) is continuous for each simple
root \(\beta\), so the absolute evaluations are bounded on \(U\).
`exists_normOneTruncationFamilyUniformL2BoundOn` now applies to \(\phi(U)\).
Its threshold is chosen before \(U\) and \(\phi\), and it gives one bound
for all \(x\in C\) and \(y\in U\), with the supplied \(K\) and quotient
Haar measure.

The Fréchet lift uses the continuation of Bernstein and Lapid, *On the
meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37
(2024), Theorem 2.3(1), p. 191, and the Corollary in §8.6, p. 226, which
is the hypothesis `EisensteinMeromorphicContinuationStatement.{0}`. The
square-integrability argument rests on the estimate of Arthur, *A trace
formula for reductive groups II* (1980), Lemma 1.4 and its proof, printed
pp. 95–97 (PDF pp. 10–12). Arthur proves it for one fixed truncation
parameter; `exists_normOneTruncationFamilyUniformL2BoundOn` uses the
version `NormOneFamilyEstimateOnStatement` with constants common to a
root-bounded set of truncation parameters, whose Markdown explains how it
is derived.
