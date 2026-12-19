# Proof of the discriminant of a Levi element along a parabolic decomposition

`leviDiscriminant` proves `LeviDiscriminantStatement`.

## Determinants modulo the kernel

`lieDiscriminant F y` is by definition `detModuloKernel (LieAlgebra.ad F L y)`.
Here `detModuloKernel`, from `Langlands.Endoscopy.Weighted.JordanDeterminant`,
is the determinant of the map induced on the quotient by the kernel. Two
general lemmas in the namespace `LeviDiscriminant` compute it.

- `detModuloKernel_conj`: for a linear equivalence $e:V\simeq W$, the map
  $eAe^{-1}$ has kernel $e(\ker A)$. The equivalence
  `Submodule.Quotient.equiv` of the quotients conjugates the induced maps
  (checked on representatives), and `LinearMap.det_conj` gives equal
  determinants.
- `detModuloKernel_prodMap`: if $C$ is injective, the kernel of
  $A\times C$ is $\ker A\times 0$. The map $(a,b)\mapsto(\bar a,b)$
  descends to a bijection from $(V_1\times V_2)/(\ker A\times 0)$ onto
  $(V_1/\ker A)\times V_2$. This bijection conjugates the map induced by
  $A\times C$ to the product of the map induced by $A$ with $C$. Then
  `LinearMap.det_conj` and `LinearMap.det_prodMap` give
  `detModuloKernel A * det C`.

## Invariance

`lieDiscriminant_lieEquiv`: for a Lie algebra equivalence $\varphi$,
$\operatorname{ad}\varphi(y)=\varphi\circ\operatorname{ad}y\circ\varphi^{-1}$
by `LieEquiv.map_lie`, and `detModuloKernel_conj` applies.

## Factorization

Write $A=\operatorname{ad}e(z)$ on $\mathfrak g$, $A_{\mathfrak l}=
\operatorname{ad}z$ on $\mathfrak l$, and $A_{\mathfrak n}$,
$A_{\bar{\mathfrak n}}$ for the restrictions of $A$ to $\mathfrak n$ and
$\bar{\mathfrak n}$. The space $\mathfrak l$ is finite dimensional because
$e$ is injective.

1. The map $j:\mathfrak l\times(\mathfrak n\times\bar{\mathfrak n})\to
   \mathfrak g$, $(a,b,c)\mapsto e(a)+b+c$, is bijective. Injectivity uses
   the two disjointness hypotheses in turn and the injectivity of $e$.
   Surjectivity uses $e(\mathfrak l)\oplus(\mathfrak n+\bar{\mathfrak n})
   =\mathfrak g$ and `Submodule.mem_sup`.
2. Since $[e(z),e(a)]=e([z,a])$ and $\mathfrak n$, $\bar{\mathfrak n}$ are
   $A$-stable, $A=j\circ(A_{\mathfrak l}\times(A_{\mathfrak n}\times
   A_{\bar{\mathfrak n}}))\circ j^{-1}$.
3. $A_{\mathfrak n}\times A_{\bar{\mathfrak n}}$ is injective: a vector of
   $\mathfrak n$ or $\bar{\mathfrak n}$ killed by $A$ lies in
   $e(\mathfrak l)$ by the centralizer hypothesis, hence is zero.
4. The two lemmas above and `LinearMap.det_prodMap` give
   $D^{\mathfrak g}(e(z))=D^{\mathfrak l}(z)\det A_{\mathfrak n}
   \det A_{\bar{\mathfrak n}}$.
5. The form gives $\varphi:\bar{\mathfrak n}\to\mathfrak n^{*}$,
   $\varphi(c)(a)=B(a,c)$, and $\psi:\mathfrak n\to\bar{\mathfrak n}^{*}$,
   $\psi(a)(c)=B(a,c)$. Both are injective by the nondegeneracy
   hypotheses, so comparing dimensions with `Subspace.dual_finrank_eq` shows
   that $\varphi$ is bijective. The skewness of $\operatorname{ad}e(z)$
   gives $\varphi\circ A_{\bar{\mathfrak n}}=-A_{\mathfrak n}^{*}\circ\varphi$.
   Hence `LinearMap.det_conj`, `LinearMap.det_smul` with the scalar $-1$ and
   `LinearMap.det_dualMap` give
   $\det A_{\bar{\mathfrak n}}=(-1)^{\dim\mathfrak n}\det A_{\mathfrak n}$.
6. Substituting gives the identity over $F$ by `ring`. For the local field
   form, the absolute value is multiplicative and $|-1|=1$. Then
   `Real.sqrt_mul` and `Real.sqrt_sq` take the square root of
   $|D^{\mathfrak l}(z)|\,|\det A_{\mathfrak n}|^2$.
