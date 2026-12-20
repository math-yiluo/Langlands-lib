# The sharp action and exactness within a support

`StandardComplex.sharpAction` restricts the normalized terminal quotient
functor in removed-root degree $|\Delta|-|I|$ to finite-length objects. This
is the degree prescribed by the support in AGIKMS v3, Appendix B,
Definition B.2.2, pp. 157–158. Here the functor at fixed $I$ can be applied
to every finite-length object. Its exactness result has a support-dependent
hypothesis. The construction uses `ParabolicFiniteLength` for all standard
parabolics. Finite length follows term by term and then by taking the
finite product and quotient. The action is additive and complex linear.

## Short exact sequences

`sharpFunctor_map_isShortExact` concerns a short exact sequence
$A \xrightarrow{f} B \xrightarrow{g} C$ of finite-length objects.
It assumes `IsExactBeforeTerminal` for $C$ at $I$. This is the local
argument for the exactness in AGIKMS Theorem B.2.3(1).

* `degreeFunctor_preservesShortExact` proves exactness in each degree
  by applying Jacquet restriction and normalized induction and solving
  the lifting problems in every coordinate.
* For each $k$, $g_k$ takes the incoming boundaries onto the incoming
  boundaries, by surjectivity one degree earlier. Degree zero has zero
  incoming boundary. This proves surjectivity and middle exactness on
  quotients, using `Function.Exact.exact_mapQ_iff` for the latter.
* For injectivity in positive degree, write $f_k x=d y$. Then $g_{k-1}y$
  is a cycle by naturality. Earlier exactness for $C$ makes it a boundary,
  so one may lift it to a boundary $b$ in $B$. Now $y-b=f_{k-1}a$.
  Naturality, the square-zero differential and injectivity of $f_k$ give
  $x=d a$. At degree zero the original injection suffices.

The argument is made in the complex indexed by removed subsets, and
`sharpFunctor_map_isShortExact` reindexes it by complements. No global
support splitting is required for this calculation.
