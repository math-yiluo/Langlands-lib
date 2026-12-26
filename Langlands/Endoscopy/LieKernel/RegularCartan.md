# Regular points of the Lie algebra of a rational maximal torus

The module `Langlands.Endoscopy.LieKernel.RegularCartan` studies a rational maximal
torus $t\colon S\to G$ of a connected reductive group $G$ over a field $F$ and the
image $X=dt(v)\in\mathfrak g(F)$ of a tangent vector $v\in\operatorname{Lie}S(F)$. It
shows that, when $F$ has characteristic zero, $X$ is regular in the sense of
`Langlands.Endoscopy.LieKernel.Regular`, with centralizer $S$, exactly when every root
of $S$ over a separable closure takes a nonzero value on $v$. This is the classical
description of the regular semisimple elements of the Lie algebra of a maximal torus in
characteristic zero: $Z_G(X)=S$ if and only if $d\alpha(X)\neq0$ for every root
$\alpha$. Only the implication from nonvanishing roots to the centralizer being $S$
(`centralizer_eq`) uses characteristic zero; the converse (`rootValue_ne_zero`) and the
nonvanishing of the discriminant under the root condition (`lieDiscriminant_ne_zero`)
hold over any field. The characteristic-zero hypothesis cannot simply be dropped: in
characteristic two the class of $\operatorname{diag}(1,0)$ in
$\operatorname{Lie}(\mathrm{PGL}_2)$ has nonzero root value, yet the Weyl reflection
fixes it modulo scalar matrices, so its centralizer is larger than the diagonal torus.
The proof here is assembled from the Library's results on pinned toral elements.

Fix a separable closure $K$ of $F$ (`IsSepClosure F K`). The *root condition* on $v$
is

$$\forall i,\quad d\alpha_i(v_K)\neq0,$$

where $v_K$ is the image of $v$ in $\operatorname{Lie}S_K(K)$
(`(Lie.kernelBaseChangeEquiv F K S.toGrp K).symm (lieKernelMap S.toGrp (Algebra.ofId F K) v)`),
$\alpha_i$ runs over the roots of the pinning below, and $d\alpha_i(v_K)$ is the dual
part of `Lie.characterValue α_i v_K`.

## The pinning

`pinning K hG t ht : GaloisPinningData F K G` is a Galois pinning datum whose torus is
$S$ and whose inclusion is $t$. Its fields come from the Library as follows: $G_K$ is
connected reductive (`IsConnectedReductive.baseChange_fieldPoint`), $t_K$ is a maximal
torus (`maximalTorusBaseChange`) and $S_K$ is split
(`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`). The root datum
is a chosen one from `rootDatumExistence`, with the base
`LinearAlgebra.RootDatumBase.base` and the pinning `RootPinning.ofSplitMaximalTorus`.
The datum is built by hand rather than taken from a general existence statement, so
that its torus is the given $S$.

## Statements

All statements take `hG : IsConnectedReductive G`, `t : S.toGrp ⟶ G` with
`ht : IsMaximalTorus t`, and `v : lieKernel S.toGrp F`; `hroot` is the root condition.

* `weyl_unit d`: if $F$ has characteristic zero, the order of the Weyl group of the
  pinning `d` is a unit in $K$.
* `exists_tangent_unit d hξ`: a tangent vector $\xi$ of the split torus with all root
  values nonzero has a toral evaluation point $x$ (`IsToralTangent ξ x`) at which the
  root discriminant is a unit.
* `centralizer_eq K hG t ht v hroot` (for $F$ of characteristic zero): the centralizer
  `Lie.elementCentralizer G (Lie.targetMap t F v)` is represented by $t$.
* `isRegularToral K hG t ht v hroot`: $dt(v)$ is a regular toral element
  (`RationalLie.IsRegularToral`).
* `mem_range_iff_lie_eq_zero X t he Y`: over any field $k$, if the centralizer of $X$
  is represented by $t$, then $Y$ lies in the image of $dt$ (`Lie.targetMapLinear`)
  if and only if $[X,Y]=0$.
* `toralVector_pinning K hG t ht v`: the toral vector of the pinning at $v_K$ is the
  image of $dt(v)$ in $\mathfrak g(K)$ (`Lie.kernelFieldExtension`).
* `centralizer_pinning K hG t ht v hZ`: if the centralizer of $dt(v)$ is represented by
  $t$, then the centralizer of its image in $\mathfrak g(K)$ is represented by $t_K$.
* `rootValue_ne_zero K hG t ht v hZ`: the converse of `centralizer_eq`. If the
  centralizer of $dt(v)$ is represented by $t$, then $v$ satisfies the root condition.
* `lieDiscriminant_ne_zero_of_aeval a N h0 h`: in a finite-dimensional Lie algebra, if
  $\operatorname{ad}a\cdot N(\operatorname{ad}a)=0$ for a polynomial $N$ with
  $N(0)\neq0$, then the Lie discriminant of $a$ (the determinant of $\operatorname{ad}a$
  on the quotient by its kernel) is nonzero.
* `lieDiscriminant_ne_zero K hG t ht v hroot`: under the root condition,
  `lieDiscriminant F (dt v) ≠ 0`.

## Proofs

`weyl_unit`: the Weyl group is finite (`finite_weylGroup`) and $K$ has characteristic
zero. `exists_tangent_unit`: `Ngo.toralTangent` gives an evaluation point $e(\xi)$ at
which every character takes the value $d\chi(\xi)$. The root discriminant is the
product of the roots (`rootDiscriminant_val`), so its value is
$\prod_i d\alpha_i(\xi)\neq0$.

`centralizer_eq`. By `exists_tangent_unit` and `weyl_unit`,
`GeometricLie.full_of_pinning` (with `weylUnitCentralizer`) shows that the centralizer
of $v_K$ is a full toral centralizer. The image of $dt(v)$ under $\operatorname{Ad}(1)$
over $K$ is $dt_K(v_K)$ (`lieKernelMap_target`). So `GeometricLie.toralConjugation`
with $g=1$ gives a maximal torus $j'\colon T'\to G$ representing the centralizer of
$X=dt(v)$. The torus $t$ centralizes $X$ (`Lie.range_le_elementCentralizer_target`),
so $t=j'\circ q$ for a morphism $q\colon S\to T'$ (`IsRepresentedBy.factorHom`). The factor $q$ is a
maximal torus (`IsMaximalTorus.of_comp`) and hence an isomorphism
(`IsMaximalTorus.isIso_of_torus`). Thus the range of $t$ is the range of $j'$, which is
the centralizer.

`isRegularToral`: the witnesses are $K$, the split pinning, $v_K$, the root condition
and $g=1$, using `Lie.kernelBaseChangeEquiv_target`.

`mem_range_iff_lie_eq_zero`. The Lie algebra of the centralizer subgroup functor is the
image of $dt$ (`SubgroupFunctor.lie_eq_range`). One direction is
`mem_elementCentralizerLie_of_lie_eq_zero`. For the other, membership in
`elementCentralizerLie` means that the adjoint differential at $X$ kills $Y$ in finite
coordinates (`mem_elementCentralizerLie_iff_adjointDifferential_self`). That
differential is the bracket (`adjointDifferentialLieHom_apply_bracket`), so $[X,Y]=0$.

`toralVector_pinning` unfolds both sides to the image of $v_K$ under $dt_K$
(`Lie.kernelBaseChangeEquiv_target`, `lieKernelMap_target`). `centralizer_pinning`
combines `Lie.elementCentralizer_fieldBaseChange` with
`SubgroupFunctor.IsRepresentedBy.baseChange`.

`rootValue_ne_zero`. Suppose $d\alpha_i(v_K)=0$. The root $\alpha_i$ is a root of
$t_K$ (`isRootDatum`), so its weight space contains some $w\neq0$. By
`PinnedOrbit.toral_bracket`, $[\text{toral vector},w]=d\alpha_i(v_K)\,w=0$. By
`toralVector_pinning`, `centralizer_pinning` and `mem_range_iff_lie_eq_zero` over $K$,
$w$ is in the image of $dt_K$, which lies in the zero weight space
(`Lie.targetMap_mem_weightSpace_zero`). Weight spaces of a split torus are independent
(`isInternal_weightSpace_of_isSplitTorus`) and $\alpha_i\neq0$, so $w=0$, a
contradiction.

`lieDiscriminant_ne_zero_of_aeval`. By `RegularToralSemisimpleProof.adKernelStable_of_aeval`,
$\operatorname{ad}a(\operatorname{ad}a\,w)=0$ implies $\operatorname{ad}a\,w=0$. Hence
the map induced by $\operatorname{ad}a$ on $L/\ker\operatorname{ad}a$ is injective, and
its determinant is nonzero (`LinearMap.det_eq_zero_iff_ker_ne_bot`).
`lieDiscriminant_ne_zero` applies this to the polynomial $N$ from
`RationalLie.regularToralSemisimple` for the regular toral element of
`isRegularToral`.
