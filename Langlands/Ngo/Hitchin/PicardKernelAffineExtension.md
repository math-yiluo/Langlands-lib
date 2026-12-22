# Representing the stack kernel from its values on affine tests

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), Proposition 4.8.2(3), p. 68, and §4.9.1, p. 69, describe
the kernel $R_a$ of $P_a\to P_a^\flat$ as an affine group of finite type,
the product of the local groups $R_v(a)$ of Lemma 3.8.1. The local groups
are defined through their points with values in algebras over the residue
field, so a comparison with the kernel can only be made on affine tests.
`PicardKernelAffineExtensionStatement` is the general step from such a
comparison to a `PicardKernelRepresentation` as in
`Langlands.Ngo.Hitchin.PicardKernel`. Such a representation tests all
schemes over the base. The statement is internal to the Library: it
isolates the descent argument implicit in Ngô's identification of $R_a$
with a group scheme.

## Statement

Let $\Omega$ be a commutative ring, $Y$ a scheme over $\operatorname{Spec}
\Omega$, and $j:J\to K$ a map of commutative group schemes on $Y$ with $J$
affine. Let $G$ be a group scheme over $\operatorname{Spec}\Omega$ which is
affine and locally of finite type. For an $\Omega$-algebra $A$ write
$\operatorname{Spec}A$ for `(algSpec (CommRingCat.of Ω)).obj (op A)`. The
hypotheses are:

* for each $A$, an equivalence $\beta_A$ from the classes
  `(picardKernel Y j).obj (op (Spec A))` to the maps
  $\operatorname{Spec}A\to G$ over $\Omega$;
* naturality: for every map $g:\operatorname{Spec}A'\to
  \operatorname{Spec}A$ over $\Omega$ and every class $q$, the restriction
  of $q$ along $g$ goes to $g$ followed by $\beta_A(q)$. Since `algSpec` is
  fully faithful, these maps are exactly the maps induced by
  $\Omega$-algebra maps $A\to A'$;
* thinness: on every scheme $T$ over $\Omega$, the groupoid
  `picardKernelFiber Y j T` has at most one arrow between two objects;
* multiplicativity on affine tests: if $Q$ is a kernel product of $R$ and
  $S$ in the sense of `IsKernelProduct`, then $\beta_A[Q] =
  \beta_A[R]\cdot\beta_A[S]$ in the group of points of $G$.

The conclusion is a `PicardKernelRepresentation` $E$ of $j$ with an
isomorphism of group schemes $e:E_{\mathrm{group}}\cong G$ such that, on
every affine test, the classifying point `E.point F` followed by $e$ is
$\beta_A[F]$.

The file states the result and does not prove it.

## Mathematical argument

By `Langlands.GroupScheme.FppfTorsor.quotientStackStatement`, the quotient
objects of the affine group $J$ acting on $K$ form an fppf stack over $Y$. Restricting along
$T\mapsto T\times_\Omega Y$, Zariski covers of $T$ give fppf covers of the
families. Together with thinness, the classes form a Zariski sheaf on
schemes over $\Omega$. So does the functor of points of $G$, and the affine
schemes over $\Omega$ are a dense subsite for the Zariski topology.
Hence the natural equivalences $\beta_A$ extend uniquely to an isomorphism
of presheaves on all schemes over $\Omega$. Contracted products exist on
every test by `Langlands.GroupScheme.FppfTorsor.twistedTorsorStatement`. A kernel product therefore exists
on every $T$ and restricts to kernel products on affine opens, so
multiplicativity holds on all tests. Kernel products are symmetric up to
isomorphism, so the group of points of $G$ on affine tests is commutative.
Thus $G$ is commutative, being affine. This gives the commutative group
scheme of $E$, its affineness, and finite type.
