# Arthur's constants of degree-two elements

This module computes Arthur's constant
$c(Y)=\sum_S\langle\mu_{S,d}(Y),\nu\rangle\,\theta_S(\nu)^{-1}$
(`RealLeviDatum.arthurConstant`, `ArthurCoefficient.lean`) on the elements
$xy+yx$ of $U(\mathfrak g)$, for $x$ and $y$ of opposite
$\mathfrak a$-weights $\pm\langle r,\cdot\rangle$. In codimension
$d=\dim\mathfrak a_M-\dim\mathfrak a_G=1$ it is
$-2B(x,y)\,|\langle r,X\rangle|$, and it vanishes for $d\ne1$ or when $r$
vanishes on $\mathfrak a$. These are the terms of the function $C^G_M$ of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.1.7, printed p. 995 (identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`), and the proof of
`Langlands.Stabilization.Local.Archimedean.ArthurCasimirStatement` in
`ArthurCasimirProof.lean` uses them. The declarations are internal lemmas in
the namespace `Langlands.Stabilization.Local.Archimedean.ArthurCasimir`.

Throughout, `D : RealLeviDatum L H E`, $\mathfrak a$ = `D.a`,
$\mathfrak a_G$ = `centralSpace D.R` (the common kernel of the roots), and
$X\in\mathfrak a$ is a unit vector orthogonal to $\mathfrak a_G$.

## Geometry in codimension one

- `centralSpace_le`, `mem_centralSpace_iff`: $\mathfrak a_G\subseteq
  \mathfrak a$ (from `RealLeviDatum.isLeviSpace`), and $z\in\mathfrak a_G$
  if and only if $\langle\alpha,z\rangle=0$ for all $\alpha\in R$.
- `coe_ne_zero_of_norm`, `inner_self_of_norm`: $X\neq0$ and
  $\langle X,X\rangle=1$.
- `sub_mem_centralSpace`: if $d=1$, then $z-\langle X,z\rangle X\in
  \mathfrak a_G$ for $z\in\mathfrak a$. Here $\mathfrak a_G$ has codimension
  one in $\mathfrak a$, and $X\notin\mathfrak a_G$, so
  $\mathfrak a=\mathfrak a_G\oplus\mathbb RX$.
- `inner_eq_mul`, `restrictedRoot_eq`: for $d=1$, $\alpha\in R$ and
  $z\in\mathfrak a$, $\langle\alpha,z\rangle=\langle\alpha,X\rangle
  \langle X,z\rangle$, so the projection of $\alpha$ to $\mathfrak a$ is
  $\langle\alpha,X\rangle X$.
- `neg_norm`, `neg_orthogonal`: $-X$ satisfies the same hypotheses.
- `exists_inner_pos`: some root is positive at $X$. Otherwise every root
  would vanish at $X$ (with $\alpha$, $-\alpha$ is a root), so $X$ would lie
  in $\mathfrak a_G$, to which it is orthogonal.
- `isRegular_of_unit`, `posSet_mem_parabolics`: for $d=1$, $X$ is regular,
  so its chamber `posSet D.R X` lies in `parabolics D.R D.a`.
- `posSet_eq_of_pos`, `posSet_ne`, `parabolics_eq`: for $d=1$ the chambers
  are exactly those of $X$ and of $-X$, and they differ. A regular $h$ has
  $\langle\alpha,h\rangle=\langle\alpha,X\rangle\langle X,h\rangle$ with
  $\langle X,h\rangle\ne0$ (a root positive at $X$ does not vanish at
  $h$). So its chamber is that of $X$ or of $-X$, according to the sign of
  $\langle X,h\rangle$.

## $\theta$ in codimension one

- `exists_pos_of_mem_restrictedRoots`, `exists_pos_of_mem_simpleRoots`,
  `inner_pos_of_mem_restrictedRoots`: the restricted roots, hence the simple
  roots, of the chamber of $X$ are positive multiples $tX$.
- `simpleRoots_nonempty`: the restricted root with the least value of
  $\langle\cdot,X\rangle$ is not a sum of two restricted roots, so it is
  simple.
- `simpleRoots_subsingleton`: if the Gram volume of the simple roots is
  nonzero, there is only one, since the Gram matrix of two or more multiples
  of $X$ is $vv^{\mathsf T}$, of determinant zero (`det_vecMulVec'`;
  `det_eq_apply_default` handles a single index).
- `apply_ι_smul`, `theta_aux`, `theta_posSet`: if
  $\theta_{S_X}(\nu)\ne0$, then $\theta_{S_X}(\nu)=\nu(X)$. The nonvanishing
  forces a nonzero Gram volume, hence a single simple root $tX$ with $t>0$.
  Its Gram volume is $t$, and $\nu(tX)=t\,\nu(X)$.

## The constants

- `homogeneousEvaluation_neg_smul_ι_of_eq_one`,
  `homogeneousEvaluation_neg_smul_ι_of_ne_one`: the degree-$d$ evaluation of
  $-(c\,a)$, $a\in A$, is $-c\,\nu(a)$ for $d=1$ and $0$ otherwise.
- `term_posSet`: for $d=1$, $\theta_{S_X}(\nu)\ne0$, $r\in R$ with
  $\langle r,X\rangle\ne0$, $x$ of $\mathfrak a$-weight
  $\langle r,\cdot\rangle$ and $y$ of $\mathfrak a$-weight
  $-\langle r,\cdot\rangle$, the term of the chamber of $X$ in $c(xy+yx)$
  is $-B(x,y)\,|\langle r,X\rangle|$. If $\langle r,X\rangle>0$ then
  $r\in S_X$ and `arthurProjection_pos` gives
  $\mu(xy+yx)=-B(x,y)\langle r,X\rangle X$, whose evaluation divided by
  $\theta=\nu(X)$ is $-B(x,y)\langle r,X\rangle$. If
  $\langle r,X\rangle<0$ then $-r\in S_X$, and `arthurProjection_neg` (with
  the symmetry of $B$) gives $-B(x,y)\langle -r,X\rangle$.
- `arthurConstant_codim_one`: for $d=1$, $\theta_S(\nu)\ne0$ for every
  chamber, and $x$, $y$, $r$ as above,
  \[
   c(xy+yx)=-2\,B(x,y)\,|\langle r,X\rangle| ,
  \]
  the sum of `term_posSet` for $X$ and for $-X$ (`parabolics_eq`).
- `arthurConstant_zero_weight`: $c(xy+yx)=0$ for $x,y\in\mathfrak q$ of
  $\mathfrak a$-weight zero (`arthurProjection_zero`).
- `arthurConstant_of_ne_one`: for $d\ne1$, $r\in R$ with
  $r_{\mathfrak a}\ne0$, and $x$, $y$ of $\mathfrak a$-weights
  $\pm\langle r,\cdot\rangle$, $c(xy+yx)=0$. For each chamber, $r$ or $-r$
  lies in it, because the chamber's regular element pairs nonzero with
  $r$. So $\mu_S(xy+yx)$ is a multiple of an element of $A$, whose
  homogeneous component of degree $d\ne1$ vanishes.
