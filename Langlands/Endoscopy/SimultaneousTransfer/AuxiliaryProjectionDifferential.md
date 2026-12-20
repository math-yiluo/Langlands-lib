# Semisimplicity of the differential at a torus point

This module shows that $1 - d\sigma$ has no nontrivial Jordan block for the eigenvalue
zero, i.e. $(1 - d\sigma)^2 X = 0$ implies $(1 - d\sigma) X = 0$. Here $d\sigma$ is the
differential of a twisted adjoint action $\sigma$ that becomes conjugation by a point of a
maximal torus over an algebraic closure. This is the hypothesis of
`Auxiliary.fixes_of_semisimple`. It is a form of the classical fact that a semisimple
element acts semisimply in the adjoint representation: a point of a split torus acts on
each weight space by a scalar.

## Results

- `apply_eq_zero_of_apply_apply_eq_zero_of_isInternal`: let $V$ be a vector space over a
  field with an internal direct sum decomposition $V = \bigoplus_i W_i$
  (`DirectSum.IsInternal`), and let $f$ be an endomorphism acting on each $W_i$ by a
  scalar $c_i$. Then $f(f X) = 0$ implies $f X = 0$.
  *Proof.* Write $X$ as the image of $x \in \bigoplus_i W_i$. The map scaling the $i$-th
  component by $c_i$ (`DFinsupp.mapRange.addMonoidHom`) is intertwined with $f$ by the
  summation map, checked on single components with `DirectSum.addHom_ext`. Injectivity of
  the summation map gives $c_i^2 x_i = 0$ for all $i$. Hence $c_i x_i = 0$ for all $i$, so
  $f X = 0$.
- `targetMapLinear_innerIso_torusPoint`: for a homomorphism $j : T \to G$ from a
  commutative group, a rational point $t$ of $T$ and a vector $X$ in the weight space of
  a character $\chi$ (`weightSpace j χ`), the differential of conjugation by $j(t)$ maps
  $X$ to $\chi(t) X$. The differential of $\operatorname{int}(g)$ is the adjoint action of
  $g$ (`Lie.targetMapLinear_innerIso`). The defining property of `weightSpace`, applied to
  the coefficient algebra $k$ itself and the constant point $t$, gives the claim.
- `sub_targetMapLinear_innerIso_torusPoint`: if moreover $T$ is a split torus and $G$ is
  affine and locally of finite type, then
  $1 - d\operatorname{int}(j(t))$ has no nontrivial Jordan block for the eigenvalue zero.
  The weight spaces form an internal direct sum (`isInternal_weightSpace_of_isSplitTorus`),
  and on the weight space of $\chi$ the endomorphism is the scalar $1 - \chi(t)$. Apply the
  first item.
- `sub_targetMapLinear_of_baseChange`: let $K/F$ be a field extension and $\sigma$ an
  endomorphism of an affine group $J$ locally of finite type over $F$. If
  $1 - d(\sigma_K)$ on $\operatorname{Lie}(J_K)(K)$ has no nontrivial Jordan block for the
  eigenvalue zero, then neither does $1 - d\sigma$ on $\operatorname{Lie}(J)(F)$. The
  scalar extension map `Lie.kernelFieldExtension` is injective
  (`Lie.kernelFieldExtension_injective`) and additive. It intertwines $d\sigma$ with
  $d(\sigma_K)$ (`Lie.kernelFieldExtension_target`), hence also $1 - d\sigma$ with
  $1 - d(\sigma_K)$.
- `sub_adjointDifferential_of_torusPoint`: let $J$ be connected reductive over $F$ and
  $\bar F$ an algebraic closure. Suppose $j : T \to J_{\bar F}$ is a maximal torus and $t$
  is a rational point of $T$ with
  $(\operatorname{Ad}_\varphi(P))_{\bar F} = \operatorname{int}(j(t))$. Then
  $1 - $ `adjointDifferential φ P` has no nontrivial Jordan block for the eigenvalue zero.
  The base change $J_{\bar F}$ is connected reductive
  (`IsConnectedReductive.baseChange_toAlgebraicClosure`), so it is smooth and affine. A
  torus over an algebraically closed field is split
  (`RelativeTorus.IsTorus.isSplitTorus_of_isAlgClosed`). Combine the previous two items.
