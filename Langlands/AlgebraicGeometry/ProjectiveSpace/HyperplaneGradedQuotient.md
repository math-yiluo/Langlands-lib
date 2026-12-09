# The polynomial quotient by a hyperplane equation

Let \(K\) be a field and \(c=(c_j)\) a vector of \(n+2\) coefficients. The polynomial \(f=\sum_j c_j X_j\) is `hyperplaneEquation c`. If \(c_k\ne 0\), `hyperplaneGradedRestriction c k` sends \(X_k\) to \(-c_k^{-1}\sum_{j\ne k}c_jX_j\) and retains the other variables, indexed by `k.succAbove`. `ProjectiveHyperplaneGradedQuotientStatement` states that this map is surjective in each degree and its kernel is \((f)\).

The Lean proof `projectiveHyperplaneGradedQuotient` uses the inclusion of the retained variables as a graded section of the substitution. Modulo \((f)\), including the result of substitution gives back the original polynomial. This equality is checked on constants and variables, using \(X_k-\operatorname{rename}(X_k\text{ after substitution})=c_k^{-1}f\) for the eliminated variable. The substitution sends \(f\) to zero, which gives the reverse kernel inclusion.

This is the homogeneous coordinate ring calculation underlying the identification of a hyperplane in \(\mathbf P^{n+1}_K\) with \(\mathbf P^n_K\). Serre uses this identification to apply induction on the dimension in the proof of Lemma 8. [Serre, *Géométrie algébrique et géométrie analytique*, no. 16, Lemma 8](https://www.numdam.org/item/AIF_1956__6__1_0/).
