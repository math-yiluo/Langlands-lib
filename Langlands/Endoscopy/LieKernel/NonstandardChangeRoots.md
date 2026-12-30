# Roots of a regular chart and roots of the pinned torus

The module `Langlands.Endoscopy.LieKernel.NonstandardChangeRoots` relates two descriptions
of the roots at a regular semisimple element $z$ of a pinned group $D$ over $F$ with
splitting field $K$. In the first, a torus $T$ over $F$ carries the tangents and its roots
are characters of $T_K$. In the second, a geometric point $g$ conjugates the rational
tangents into the pinned torus and the roots are the pinned roots. Everything is proved at
the level of Lie algebras, using weight vectors.

## Split tori

- `exists_tangent_coord`: every integral functional $U$ on the characters of a split torus
  is the coordinate vector of a tangent vector. That is, $d\chi(t)=U(\chi)$ for all
  $\chi$. This uses `Ngo.toralTangent`.
- `exists_functional_ne`: in characteristic zero, a nonzero character is detected by an
  integral functional, a basis coordinate followed by $\mathbb Z\to k$.

## Chart values and brackets

For a torus $T$ over $F$, a rational tangent $v$ and a character $\alpha$ of $T_K$,
`chartValue K v α` is $d\alpha(v_K)$. It is the $\varepsilon$-coefficient of $\alpha$ at
the extension `Lie.kernelFieldExtension` of $v$. This is the value used in
`WeilRootChangeStatement`.

- `kbcle_kernelFieldExtension`: under `Lie.kernelBaseChangeLinearEquiv`, the extension of
  a rational tangent is its coefficient extension.
- `chart_bracket`: let $u$ be a weight vector of $T_K$ for $\alpha$, transported to
  $\operatorname{Lie}(G)(K)$. It is an eigenvector of the extended tangent $i(v)_K$ with
  eigenvalue `chartValue K v α`. The proof uses `bracket_of_mem_weightSpace` over $K$,
  `Lie.kernelFieldExtension_target` and `Lie.kernelBaseChangeLinearEquiv_lie`.
- `chart_eigen`: conversely, a common eigenvector of the extended rational tangents of a
  torus split over $K$ comes from a weight of $T_K$ with these chart values. This uses
  `exists_weight_of_eigen`.
- `pinned_eigen`: the same statement for the pinned toral vectors `vec`. The weights are
  then characters of the pinned torus and the eigenvalues are their pinned coordinates.

## Conjugation

Let `AtTorus D g (i v) (U v)` hold for all rational tangents $v$.

- `chart_to_pinned`: each root $\alpha$ of $T_K$ gives a weight $\chi$ of the pinned torus
  with nonzero weight space and $U_v(\chi)=d\alpha(v)$ for all $v$. Transport a weight
  vector by $\operatorname{Ad}(g)$, which preserves brackets (`Lie.adjoint_lie`), and apply
  `pinned_eigen`.
- `pinned_to_chart`: each pinned weight with nonzero weight space gives a weight of $T_K$
  with the corresponding chart values. Apply $\operatorname{Ad}(g)^{-1}$ and `chart_eigen`.

## Separation

- `coordForm` and `span_kernelFieldExtension`: the differential of a character is a
  $K$-linear form. The extended rational tangents span the tangent space of $T_K$, by
  `Lie.mem_span_range_lieKernelMapLinear`.
- `chartValue_ext`: a character of a torus split over $K$ is determined by its chart values
  (characteristic zero). Two characters with equal chart values have equal differentials.
  Evaluating at the tangents of `exists_tangent_coord` then shows that every integral
  functional agrees on them.
- `mem_span_toral`: for a regular chart of $z$ (a torus representing the centralizer of
  $z$), the toral points $U_v$ span all pinned toral points over $K$. Every pinned toral
  vector commutes with $\operatorname{vec}X=\operatorname{Ad}(g)z_K$. Its conjugate by
  $g^{-1}$ therefore lies in the Lie algebra of the centralizer of $z_K$
  (`Lie.mem_elementCentralizerLie_of_lie_eq_zero`). That Lie algebra is the image of the
  tangent space of $T_K$ (`Lie.elementCentralizer_isRepresentedBy_baseChange` and
  `SubgroupFunctor.lie_eq_range`), which is spanned by the extended rational tangents.
- `pinned_ext`: consequently two pinned characters with equal coordinates $U_v$ for all
  rational tangents $v$ are equal.

The comparison of roots of conjugate tori through their Lie algebras is implicit in
J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §§3.1–3.2,
pp. 162–165, where root values $\alpha(X)$ at regular elements are compared across groups.
