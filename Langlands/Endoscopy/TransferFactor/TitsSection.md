# Root homomorphisms and the Tits section of a pinning

This module states the construction of the representatives $n(\omega)$ of Weyl
group elements in Langlands–Shelstad, *On the definition of transfer factors*
(Math. Ann. 278, 1987), §2.1. LS take it from Springer. These representatives
enter the splitting invariant $\lambda(T)$ of LS §2.3, and through it the term
$\Delta_I$.

Throughout, $G$ is an affine group scheme over a field $k$, and
`p : SplitPinning G` is a split pinning. It consists of a split maximal torus $T$
(`p.inclusion`), a reduced root datum of $(G,T)$ (`p.rootDatum`), a base
(`p.base`), and, for each simple root $a$, a trivialization of its weight space in
the Lie algebra (`p.pinning`). Points over $k$ are morphisms
`Over.mk (𝟙 (Spec k)) ⟶ G.X`. They form a group, as for any group scheme.

## Definitions

- `AdditiveGroup k` is the additive group $\mathbf G_a$, the Library's
  `VectorGroup.groupScheme (CommRingCat.of k) 1`.
- `rootPoint x c` is the $k$-point $x(c)$ of $G$, for a homomorphism
  $x\colon\mathbf G_a\to G$ and $c\in k$. It composes the scalar point
  `VectorGroup.scalarPoint` with $x$.
- `IsNormalizedRootHom i α X x` says that $x\colon\mathbf G_a\to G$ has two
  properties. First, $x$ is equivariant for the torus through the character
  $\alpha$, in the sense of `VectorGroup.IsTorusEquivariant`:
  $t\,x(c)\,t^{-1}=x(\alpha(t)c)$ on points over every $k$-scheme. Second, the
  differential of $x$ sends the unit tangent vector of $\mathbf G_a$ to $X$. The
  unit tangent vector is `PolynomialPoint.vectorTangent (fun _ => 1)`, a point over
  the dual numbers. The Lie algebra is the Library's `lieKernel`, the kernel of
  reduction on points over the dual numbers. In characteristic zero this is the
  homomorphism $c\mapsto\exp(cX)$ of LS.
- `pinnedRootVector p a` is the simple root vector $X_a$, the image of $1$ under
  the trivialization `p.pinning.trivialization a`.
- `IsSimpleTitsElement p a n` says that $n=x_a(1)\,y(-1)\,x_a(1)$, where:
  - $x_a$ satisfies `IsNormalizedRootHom` for the root $a$ and $X_a$;
  - $y$ is equivariant for $-a$;
  - $n$ normalizes $T$, that is, `IsNormalizingPoint` holds for some automorphism
    of $T$.

  LS define $n(\alpha)=\exp X_\alpha\exp(-X_{-\alpha})\exp X_\alpha$, where
  $X_{-\alpha}$ is fixed by $[X_\alpha,X_{-\alpha}]=H_\alpha$. Then $n(\alpha)$ is
  the image of $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ under the homomorphism
  $\mathrm{SL}_2\to G$ of the triple $\{X_\alpha,H_\alpha,X_{-\alpha}\}$. Here
  $X_{-\alpha}$ is fixed instead by the condition that the product normalizes
  $T$. For $\mathrm{SL}_2$ with $x_a(c)=\begin{pmatrix}1&c\\0&1\end{pmatrix}$ and
  $y(c)=\begin{pmatrix}1&0\\\lambda c&1\end{pmatrix}$, the product
  $x_a(1)y(-1)x_a(1)$ is $\begin{pmatrix}1-\lambda&2-\lambda\\-\lambda&1-\lambda\end{pmatrix}$.
  It normalizes the diagonal torus exactly when $\lambda=1$, and then it equals
  $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$. The same computation applies to the
  image of $\mathrm{SL}_2$ or $\mathrm{PGL}_2$ in $G$. This module does not prove
  in Lean that the two normalizations agree.
- `simpleReflection p a` is the reflection in the simple root $a$, as an element
  of the Weyl group `p.rootDatum.weylGroup`. It uses Mathlib's
  `RootPairing.Equiv.reflection` and `RootPairing.reflection_mem_weylGroup`.
- `IsTitsElement p w n` says that $n=n(s_{a_1})\cdots n(s_{a_r})$ for a word
  $(a_1,\dots,a_r)$ of simple roots with $s_{a_1}\cdots s_{a_r}=w$ of minimal
  length (a reduced word), each factor satisfying `IsSimpleTitsElement`. For
  $w=1$ the reduced word is empty and $n=1$, as in LS.

## What is not proved here

These definitions are relations. By Springer, cited in LS §2.1, the product over a
reduced word does not depend on the word, and root homomorphisms exist and are
unique. This module proves neither fact. LS also record that $\operatorname{Int}n(\omega)$ acts on
$T$ as $\omega$, and that $n(\varrho\omega)=\varrho(n(\omega))$ for automorphisms
$\varrho$ preserving the splitting. Statements that need these facts must assume
them.
