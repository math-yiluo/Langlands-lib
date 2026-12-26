# A representation of the stack kernel from its values on affine tests

`Langlands.Ngo.Hitchin.picardKernelAffineExtension` proves
`PicardKernelAffineExtensionStatement`. That statement abstracts the
identification of the kernel $R_a$ with an affine group of finite type in Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
Proposition 4.8.2(3), p. 68 and §4.9.1, p. 69 (see
`Langlands.Ngo.Hitchin.PicardKernelAffineExtension`). The Lean proof does not
extend presheaves from a dense subsite. It uses a universal class instead, as
follows. The auxiliary declarations are in the namespace
`Langlands.Ngo.Hitchin.AffineExtension`. They use the results of
`Langlands.Ngo.Hitchin.AffineTests`, `Langlands.Ngo.Hitchin.PicardKernelLocal` and
`Langlands.Ngo.Hitchin.PicardKernelProduct`.

## Setting

Let $\Omega$ be a commutative ring, $Y$ a scheme over $\operatorname{Spec}\Omega$,
$j:J\to K$ a map of commutative group schemes on $Y$ with $J$ affine, and $G$ a
group scheme over $\operatorname{Spec}\Omega$. The data are as in the statement:

* equivalences $\beta_A$ from classes on `spec A` to maps `spec A` $\to G$;
* naturality `hnat` along maps between affine tests;
* thinness `hthin` of every reduction groupoid;
* multiplicativity `hmul` of $\beta_A$ on kernel products.

Since $G$ is affine, `AffineTest.exists_iso_of_isAffine` gives an
$\Omega$-algebra $A_0$ and an isomorphism $\varepsilon:$ `spec A₀` $\cong G$
over $\operatorname{Spec}\Omega$.

## The universal class

Let $u=\beta_{A_0}^{-1}(\varepsilon)$ be the class on `spec A₀` classified by
$\varepsilon$. For a point $f:T\to G$, `pullbackClass` is the restriction of $u$
along $f\circ\varepsilon^{-1}:T\to$ `spec A₀`.

* `map_pullbackClass`: restricting `pullbackClass f` along $g:T'\to T$ gives
  `pullbackClass (g ≫ f)`.
* `β_pullbackClass`: on an affine test, $\beta_A$ of `pullbackClass f` is $f$.
  This follows from naturality: $\beta_A$ of the restriction of $u$ along
  $f\circ\varepsilon^{-1}$ is $f\circ\varepsilon^{-1}\circ\varepsilon=f$.
* `pullbackClass_injective`: if two points give the same class, then by
  `β_pullbackClass` they agree on every affine test, hence they are equal by
  `AffineTest.hom_ext`.
* `pullbackClass_surjective` (for $J$ affine): given a class $c$ on $T$, the maps
  $h\mapsto\beta_A(h^*c)$ are natural in the affine test by `hnat`. They glue to
  a point $f:T\to G$ by `AffineTest.exists_glue`. The classes $c$ and
  `pullbackClass f` agree on every affine test by `β_pullbackClass` and
  injectivity of $\beta_A$. They are therefore equal by `picardKernel_ext`,
  which uses thinness.

So `pointEquiv T` identifies the points $T\to G$ with the classes on $T$.
`pointEquiv_symm_map` records that its inverse is natural in $T$.
`pointEquiv_symm_spec` records that on affine tests its inverse is $\beta_A$.

## Commutativity

`mul_comm_spec`: the group of points of $G$ with values in an affine test is
commutative. Write two points as $\beta_A[R]$ and $\beta_A[S]$. By
`KernelProduct.exists_isKernelProduct` there are kernel products $Q$ of $R,S$
and $Q'$ of $S,R$. By `KernelProduct.nonempty_iso_swap` the reductions $Q$ and
$Q'$ are isomorphic. Hence
$\beta_A[R]\beta_A[S]=\beta_A[Q]=\beta_A[Q']=\beta_A[S]\beta_A[R]$ by `hmul`.
`isCommMonObj` deduces that $G$ is commutative. By
`isCommMonObj_iff_isMulCommutative` it suffices that the points of $G$ commute
on every test, and this is checked on affine tests by `AffineTest.hom_ext`.
`group` is $G$ as a commutative group scheme.

## The representation

* `represents`: the natural isomorphism from `picardKernel Y j` to the functor of
  points of `group`, with components the inverses of `pointEquiv` (followed by
  `ULift`). Naturality is `pointEquiv_symm_map`. `kernelValue_represents`
  computes the classifying point of a reduction as the inverse of `pointEquiv`
  on its class.
* `representation`: the `PicardKernelRepresentation` with group `group`,
  affineness and finite type from the hypotheses on $G$, the isomorphism
  `represents`, and thinness `hthin`. For the product condition, take a kernel
  product $Q$ of $R,S$ on $T$ from `KernelProduct.exists_isKernelProduct`. The
  required identity of points $T\to G$ is checked on affine tests
  $g:$ `spec A` $\to T$ by `AffineTest.hom_ext`. After restriction along $g$,
  the inverse of `pointEquiv` becomes $\beta_A$ (`pointEquiv_symm_map`,
  `pointEquiv_symm_spec`). The restricted $Q$ is a kernel product of the
  restricted $R,S$ by `KernelProduct.isKernelProduct_reindex`, so `hmul` applies.
* `point_representation_spec`: on an affine test the classifying point of a
  reduction $F$ is $\beta_A[F]$.

`picardKernelAffineExtension` takes $E=$ `representation` and $e$ the identity
isomorphism of $G$. The compatibility with $\beta_A$ on affine tests is then
`point_representation_spec`.
