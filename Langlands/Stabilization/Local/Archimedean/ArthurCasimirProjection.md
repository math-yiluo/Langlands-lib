# Arthur's projection on elements of degree at most two

This module computes Arthur's projection
$\mu_S$ = `arthurProjection (D.P₁ S) D.A (D.V S)` (`ArthurProjection.lean`)
and Arthur's constant $c$ = `RealLeviDatum.arthurConstant`
(`ArthurCoefficient.lean`) on the elements of $U(\mathfrak g)$ that occur in
the Casimir element: $1$, $x$, and $xy+yx$. These are steps in the proof of
`Langlands.Stabilization.Local.Archimedean.ArthurCasimirStatement`
(Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.1.7, identifier `moeglin-waldspurger-2016-twisted-stabilization-2`), which
is in `ArthurCasimirProof.lean`. The declarations are internal lemmas in the
namespace `Langlands.Stabilization.Local.Archimedean.ArthurCasimir`.

Several results take the hypothesis
`hAD : ArthurDecompositionStatement`, the existence and uniqueness of
Arthur's decomposition (`ArthurProjection.lean`). The final theorem
discharges it with the Library's proof `arthurDecomposition`.

## Homogeneous evaluation

`homogeneousEvaluation d ν s` is the coefficient of $t^d$ in $s(t\nu)$.

- `homogeneousEvaluationLinear`: the same map as a linear form on
  $\mathrm{Sym}(A)$ (`homogeneousEvaluationLinear_apply` is `rfl`).
- `homogeneousEvaluation_one`: the value at $1$ is $1$ if $d=0$ and $0$
  otherwise.
- `homogeneousEvaluation_ι`: the value at $a\in A$ is $\nu(a)$ if $d=1$ and
  $0$ otherwise.

## Arthur's projection for three subalgebras

Let $\mathfrak p_1$, $A$, $V$ be Lie subalgebras of $\mathfrak g$.

- `abelianEnveloping_one`, `abelianEnveloping_ι`: the map
  $\mathrm{Sym}(A)\to U(\mathfrak g)$ sends $1$ to $1$ and $a$ to $a$.
- `ι_mul_mem_generatorRightIdeal`: $p\,b\in\mathfrak p_1U(\mathfrak g)$ for
  $p\in\mathfrak p_1$.
- `ι_mem_oppositeComponent`: $v\in\mathrm{Sym}(A)\,U_V\,V$ for $v\in V$.
- `IsArthurDecomposition.add'`, `IsArthurDecomposition.smul'`:
  decompositions add and scale.

Now assume every $Y$ has exactly one Arthur decomposition (`huniq`).

- `arthurProjection_eq`, `isArthurDecomposition_arthurProjection`: $\mu(Y)$
  is the $\mathrm{Sym}(A)$-component of that decomposition.
- `arthurProjection_add`, `arthurProjection_smul`: $\mu$ is linear.
- `arthurProjection_one`: $\mu(1)=1$.
- `arthurProjection_ι`: $\mu(x)=0$ for $x\in\mathfrak p_1+V$.
- `arthurProjection_ι_mul_add`: if $p\in\mathfrak p_1$, $a_0\in A$ and
  $[p,v]-a_0\in\mathfrak p_1$, then $\mu(pv+vp)=-a_0$, from the
  decomposition
  \[
   pv+vp=\bigl(2pv-([p,v]-a_0)\bigr)+0+(-a_0).
  \]
- `arthurProjection_ι_mul_add_of_mem`: $\mu(xy+yx)=0$ for
  $x,y\in\mathfrak p_1$.

## The chambers of a real Levi datum

Let `D : RealLeviDatum L H E` and `S ∈ parabolics D.R D.a`. For
$r\in E$, write $r_{\mathfrak a}$ = `restrictedRoot D.a r`, the orthogonal
projection of $r$ to $\mathfrak a$, and say that $x$ has
$\mathfrak a$-weight $\lambda$ if $[\iota z,x]=\lambda(z)x$ for all
$z\in\mathfrak a$.

- `lie_sub_mem_m₁`: if $x$ has $\mathfrak a$-weight
  $\langle r,\cdot\rangle$ and $y$ has $\mathfrak a$-weight
  $-\langle r,\cdot\rangle$, then
  $[x,y]-B(x,y)\,\iota(r_{\mathfrak a})\in\mathfrak m_1$. The bracket
  $[x,y]$ has $\mathfrak a$-weight zero, so it commutes with $A$. By
  invariance, $B([x,y],\iota u)=\langle r,u\rangle B(x,y)
  =B(B(x,y)\,\iota(r_{\mathfrak a}),\iota u)$ for $u\in\mathfrak a$
  (`RealLeviDatum.B_real`).
- `mem_posSpan_of_lie`, `posSpan_le_P₁`, `m₁_le_P₁`, `V_eq_negSpan`: a
  vector of $\mathfrak a$-weight $\langle r,\cdot\rangle$ with $r\in S$ lies
  in $\mathfrak p_{1,S}$. Moreover $\mathfrak m_1\subseteq\mathfrak p_{1,S}$,
  and $\mathfrak u_{\bar S}$ is the span of the basis vectors of negative
  weight (see `ArthurCasimirChambers.lean`).
- `mem_m₁_of_lie_eq_zero`: a vector of $\mathfrak q$ of
  $\mathfrak a$-weight zero lies in $\mathfrak m_1$ (it is $B$-orthogonal to
  $\mathfrak h$ by `form_cartan_rootSubmodule_eq_zero`).
- `rootSubmodule_le`: $\mathfrak q\subseteq\mathfrak p_{1,S}+\mathfrak
  u_{\bar S}$. Each basis vector of nonzero weight has $\mathfrak a$-weight
  zero, positive or negative (`zero_or_isPosOn_or_isNegOn`).
- `unique_of_hAD`: given `hAD`, Arthur's decompositions for
  $(\mathfrak p_{1,S},A,\mathfrak u_{\bar S})$ are unique, by `isLieAbelian_A`,
  `isCompl_P₁` and `A_inf_V`.
- `arthurProjection_pos`: for $r\in S$, $x$ of $\mathfrak a$-weight
  $\langle r,\cdot\rangle$ and $y$ of $\mathfrak a$-weight
  $-\langle r,\cdot\rangle$,
  $\mu_S(xy+yx)=-B(x,y)\,\iota(r_{\mathfrak a})$. Apply
  `arthurProjection_ι_mul_add` with $p=x$ and
  $a_0=B(x,y)\,\iota(r_{\mathfrak a})$.
- `arthurProjection_neg`: the same with the weights of $x$ and $y$
  exchanged, giving $-B(y,x)\,\iota(r_{\mathfrak a})$.
- `arthurProjection_zero`: $\mu_S(xy+yx)=0$ for $x,y\in\mathfrak q$ of
  $\mathfrak a$-weight zero, since both lie in $\mathfrak m_1$.

## Arthur's constant

$c(Y)=\sum_{S}\langle\mu_{S,d}(Y),\nu\rangle\,\theta_S(\nu)^{-1}$, where
$\langle\mu_{S,d}(Y),\nu\rangle$ is `homogeneousEvaluation D.codim ν`
applied to $\mu_S(Y)$.

- `arthurConstantLinear`: given `hAD`, $c$ is a linear form on
  $U(\mathfrak g)$ (`arthurConstantLinear_apply` is `rfl`).
- `arthurConstant_one`: $c(1)=0$ when $d\ge1$.
- `arthurConstant_ι`: $c(x)=0$ for $x\in\mathfrak q$, by `rootSubmodule_le`
  and `arthurProjection_ι`.
