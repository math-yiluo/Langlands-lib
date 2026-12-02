# Proof of the slice criterion for automorphy

`parabolicSliceAutomorphyCriterion` proves `ParabolicSliceAutomorphyCriterionStatement`.
It gives the sufficient direction of the criterion for automorphy on
\(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\), starting with continuity, finite level,
\(K_\infty\)-finiteness and automorphy of the normalized Levi slices, under the group and
invariance hypotheses of the statement. [Statement](AdelicParabolicSliceAutomorphyStatement.md)

The Lean proof applies `parabolicSliceAutomorphyCriterionReduction` to
`IwasawaFiniteSmoothness.iwasawaFiniteSmoothness` at universe `0`, the universe of the number
field in the criterion. The smoothness theorem turns plot-smoothness along the archimedean
points of an Iwasawa subgroup, after right translation by each element of \(K\), into adelic
smoothness of the continuous, finite-level, \(K_\infty\)-finite function.
[Smoothness proof](AdelicIwasawaFiniteSmoothnessProof.md)

The reduction uses the Iwasawa decomposition for \(P_J\). The restriction of the inverse
half-modulus twist to each right translate of \(P_J(\mathbb A)\) by \(k\in K\) factors
through the Levi retraction as the normalized slice
\(m\mapsto\delta_{P_J}(m)^{-1/2}f(mk)\). Its smoothness supplies the plot-smoothness
hypothesis. The reduction then uses a finite spanning family of normalized slices to bound
the twist by a power of the ambient height and pulls their common cofinite central
annihilator back along the Harish-Chandra homomorphism. The inverse twist carries
automorphy back to \(f\). [Reduction proof](AdelicParabolicSliceAutomorphyReduction.md)

The criterion comes from Mœglin and Waldspurger, *Spectral Decomposition and Eisenstein
Series* (1995), I.2.17, pp. 37–38. I.2.5, p. 26, gives the smoothness convention, and I.2.2,
pp. 20–21, gives the height estimates used in the reduction.
[Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
