# Restriction of scalars and the general linear affine Grassmannian

`Langlands.GroupScheme.Loop.RestrictScalarsClosedEmbeddingStatement` is a
proposition at universe `u`. This file states it and does not prove it.

It quantifies over fields $k$ and $K$, with $K$ a finite-dimensional
(`Module.Finite`) and separable (`Algebra.IsSeparable`) $k$-algebra, and over
a natural number $r$. Write $d$ for `Module.finrank k K`. It asserts that there
is a natural transformation

$$\alpha : \texttt{CommAlgCat.extendScalars}\ k\ K \mathbin{⋙}
  \texttt{grassmannian}\,\mathrm{GL}_r^{K[[t]]} \longrightarrow
  \texttt{grassmannian}\,\mathrm{GL}_{rd}^{k[[t]]}$$

of functors on commutative $k$-algebras that is a closed immersion on affine
tests (`Langlands.IsClosedImmersionOnAffines`). Here
$\mathrm{GL}_r^{K[[t]]}$ is `GeneralLinear.groupScheme (Fin r)` over
$K[[t]]$, and its Grassmannian `grassmannian` is a functor on commutative
$K$-algebras, evaluated at $K \otimes_k A$ through
`Langlands.CommAlgCat.extendScalars`; similarly
$\mathrm{GL}_{rd}^{k[[t]]}$ is `GeneralLinear.groupScheme (Fin (r * d))` over
$k[[t]]$, with Grassmannian on commutative $k$-algebras. Spelled out: for
every commutative $k$-algebra $A$ the map $\alpha_A$ is injective, and for
every point $x$ of the target over $A$ there is an ideal $I$ of $A$ such that,
for every $k$-algebra map $f : A \to B$, the image of $x$ over $B$ lies in the
image of $\alpha_B$ exactly when $f$ kills $I$.

The proposition only asserts that some such $\alpha$ exists. This is what is
needed to restrict a presentation of the target by schemes over $k$ to the
source, with `Langlands.IndSchemePresentation.ClosedSubfunctorStatement`.

## Mathematical origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, p. 39, works over a finite field $k$ with a complete local ring
$\mathcal O_v$ whose residue field $k_v$ is a finite extension of $k$; the
affine Grassmannian there is a functor on $k$-algebras $A$ built from
$\operatorname{Spec}(\mathcal O_v \hat\otimes_k A)$. With
$\mathcal O_v = K[[t]]$ and $K = k_v$ one has
$\mathcal O_v \hat\otimes_k A = (K \otimes_k A)[[t]]$. The proposition is the
step that compares this residue-extension functor with the general linear
affine Grassmannian over $k$; it is not stated in the source, which cites
the ind-projectivity of the whole functor (see
`Langlands.Ngo.ReductiveGrassmannianIndProjectiveStatement`).

The expected map is restriction of scalars on lattices. Choosing a $k$-basis
of $K$ identifies $(K \otimes_k A)((t))^r$ with $A((t))^{rd}$ and
$(K \otimes_k A)[[t]]$ with $K \otimes_k A[[t]]$, so a lattice over
$(K \otimes_k A)[[t]]$ is an $A[[t]]$-lattice stable under multiplication by
$K$. Stability under the finitely many basis elements is a closed condition.
Separability makes a $K \otimes_k A$-module that is projective over $A$
projective over $K \otimes_k A$, so every $K$-stable $A[[t]]$-lattice arises.
Without separability this fails: for $K = k(a^{1/p})$ purely inseparable and
$A = K$, the ring $K \otimes_k K$ is local and not reduced, and its residue
field is projective over $A$ but not over $K \otimes_k A$. In the source
case $k$ is finite, hence perfect, so $K / k$ is separable.
