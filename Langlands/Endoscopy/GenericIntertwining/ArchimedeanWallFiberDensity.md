# Unnormalized densities from a transverse curve

A spectral curve after parabolic refinement may lie inside the zero set of a denominator chosen in a meromorphic exhaustion. For the single-wall integrals of AGIKMS, Appendix A.6, p. 151, one can instead compute on a transverse curve and use the saturation by Iwasawa height. This page gives the internal transport argument.

`SameCurve U A` requires agreement in all fixed pictures on a punctured neighborhood of each parameter. The curves may take values in different fibers of the same two inductions. `CompactCurve.of_sameCurve` transfers the meromorphic compact-finite tests by punctured agreement. For continuity, shrink to ordinary neighborhoods of each point inside the punctured neighborhood of agreement. `DensityPair.of_sameCurve` then transfers both compositions on smooth inputs by flat transport to the pictures at the desired exponents.

Suppose the inducing representation is unitary and the heights in the two directions lie on the lines spanned by $H$ and its inverse split transport. Let $p$ be any curve such that $z\mapsto p(z)(H)$ is entire and surjective. `WeylLift.saturatedDensity` reduces the density of the two saturated operators along $p$ to the corresponding calculation along admissible curves with this same evaluation. The backward operator is returned to the original induction. Indeed, surjectivity implies $H\ne 0$. Choose a common transverse line by `exists_commonLine` and compose it with the evaluation. Surjectivity preserves nontriviality of every restricted denominator. In both orders `saturatedValue_along` supplies `SameCurve`, using the inverse split map for the backward evaluation. In the initial regions `realizes_saturatedValue` identifies the saturated operators with the integrals.

For opposite measured charts with identity representative and unitary admissible inducing data, the two applications use `CotangentChart.shifted` and `PlanarChart.shifted`. Fix $a\ne0$ and a complex shift $b$.

* `CotangentChart.saturated` uses half-turn parity $e$ and $p(z)(H)=az+b$ to give `realPair e` at $az+b$.
* `PlanarChart.saturated` uses circle weight $m$ and $p(z)(H)/2=az+b$ to give `inducedPair` of index $|m|$ at $az+b$. Here the evaluation used to select the transverse curve has slope $2a$.

These are reciprocal composition identities away from isolated parameters. The two height conditions remain hypotheses. No admissibility condition on $p$ for the original denominators is required.
