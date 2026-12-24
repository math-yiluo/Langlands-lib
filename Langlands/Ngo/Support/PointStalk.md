# Evaluating graded maps at a geometric point

Fix a prime $\ell$ and an algebraically closed field $K$ of characteristic different from $\ell$. Write $R$ for the regular condensed $\overline{\mathbf Q}_\ell$-module on the pro-étale site of $\operatorname{Spec}K$. Write $V$ for evaluation of a module at the terminal object of this site, with its coefficient vector space structure.

`PointStalkStatement` asserts that in every degree $n$ the map

$$
  \operatorname{Hom}_{D}(R[-n],A) \longrightarrow V(H^n A)
$$

is a natural linear isomorphism in the complex $A$, with no boundedness hypothesis. The grading of `gradedHom` records the shift of the source, so the left side occurs at index $-n$. The map first precomposes with `pointSectionSource`, the shift identification from the single regular module in degree $n$. It then takes degree $n$ cohomology and evaluates the resulting module map on the unit section. `pointSectionValue` fixes this formula.

This is a derived comparison for the stalk calculation in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.1, printed pp. 125–126. The description by maps out of a shifted unit permits cap products on the fibre to be compared with operators on ordinary cohomology. The statement concerns the evaluation at the geometric point itself. It makes no assertion of compatibility with a particular action or with base change.
