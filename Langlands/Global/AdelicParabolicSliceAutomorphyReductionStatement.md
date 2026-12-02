# The slice criterion for automorphy, from smoothness along an Iwasawa subgroup

The module `Langlands.Global.AdelicParabolicSliceAutomorphyReductionStatement` states one
proposition, `ParabolicSliceAutomorphyCriterionReductionStatement`. It proves nothing:

`IwasawaFiniteSmoothnessStatement.{0} → ParabolicSliceAutomorphyCriterionStatement`.

- The premise `IwasawaFiniteSmoothnessStatement` (module
  `Langlands.Global.AdelicIwasawaFiniteSmoothnessStatement`) says that a continuous function on
  \(G(\mathbb A)\) that is right invariant under an open subgroup of \(G(\mathbb A_f)\), finite
  under \(K_\infty\), and smooth along \(P(\mathbb A_\infty)\) after every right translation by
  \(K\) is smooth, for a closed subgroup \(P\) and a maximal compact subgroup \(K\) with
  \(P(\mathbb A)K=G(\mathbb A)\). It is used at the universe level `0`, the level of the number
  fields of the conclusion.
- The conclusion `ParabolicSliceAutomorphyCriterionStatement` (module
  `Langlands.Global.AdelicParabolicSliceAutomorphyStatement`) is the "if" direction of the slice
  criterion of Mœglin–Waldspurger I.2.17 for a standard parabolic \(P_J=M_JU_J\), with smoothness
  replaced by continuity and finite level: a continuous, finite-level, \(K_\infty\)-finite
  function on \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\) whose normalized slices
  \(m\mapsto\delta_{P_J}(m)^{-1/2}f(mk)\), \(k\in K\), are automorphic on
  \(M_J(F)\backslash M_J(\mathbb A)\) is automorphic.

The module `Langlands.Global.AdelicParabolicSliceAutomorphyReduction` proves the implication
(`parabolicSliceAutomorphyCriterionReduction`).

## Origin

The implication separates the analytic input of the criterion from its algebraic part. In
Mœglin–Waldspurger (I.2.17, pp. 37–38) the function is assumed smooth (I.2.5, p. 26); with
continuity alone, the smoothness of \(f\) along \(G(\mathbb A_\infty)\) follows from the
smoothness of the slices through the Iwasawa decomposition \(G(\mathbb A)=P_J(\mathbb A)K\),
which is what the premise asserts. The remaining properties of an automorphic function
(\(\mathfrak z\)-finiteness and moderate growth) follow from finitely many slices, as in the
source.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press (1995). I.2.5 (p. 26): smooth functions. I.2.17 (pp. 37–38): automorphic
  forms on \(U(\mathbb A)M(F)\backslash G(\mathbb A)\) and the slice criterion.
  [Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905)
