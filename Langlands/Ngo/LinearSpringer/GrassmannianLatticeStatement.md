# Cosets of the integral general linear group and lattices

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, printed p. 39, identifies the points of the affine Grassmannian of
$\mathrm{GL}(r)$ with lattices, and §3.6.1, printed p. 46, describes the points of
the linear affine Springer fibre as lattices in the spectral algebra. Both
descriptions start from the bijection between the cosets
$\mathrm{GL}_n(K((t)))/\mathrm{GL}_n(K[[t]])$ and the $K[[t]]$-lattices in
$K((t))^n$, sending $g\,\mathrm{GL}_n(K[[t]])$ to $g\,K[[t]]^n$.

## Statement

`Langlands.Ngo.LinearSpringer.GrassmannianLatticeStatement` asserts, for every
field $K$ and every $n$, with the definitions of
`Langlands.Ngo.LinearSpringer.Points`:

1. `latticeOf g = latticeOf h` if and only if $g$ and $h$ have the same image in
   `Grassmannian K n`, that is $g^{-1}h\in\mathrm{GL}_n(K[[t]])$;
2. every `latticeOf g` is a lattice in Mathlib's sense
   `Submodule.IsLattice (LaurentSeries K)`: it is finitely generated over
   $K[[t]]$ and spans $K((t))^n$ over $K((t))$;
3. every $K[[t]]$-submodule $L$ of $K((t))^n$ that is a lattice in this sense
   equals `latticeOf g` for some $g\in\mathrm{GL}_n(K((t)))$.

So `latticeOf` induces a bijection from `Grassmannian K n` onto the lattices in
$K((t))^n$.

## Mathematical justification

If $h=gu$ with $u\in\mathrm{GL}_n(K[[t]])$ then $u\,K[[t]]^n=K[[t]]^n$.
Conversely, if $g\,K[[t]]^n=h\,K[[t]]^n$ then $h^{-1}g$ and $g^{-1}h$ preserve
$K[[t]]^n$, so both have entries in $K[[t]]$. The image of $K[[t]]^n$ under an
invertible matrix is finitely generated and spans. Conversely, $K[[t]]$ is a
discrete valuation ring, so a finitely generated submodule of the torsion-free
module $K((t))^n$ is free. A basis of a lattice is a $K((t))$-basis of
$K((t))^n$, and the matrix with these columns is invertible and maps
$K[[t]]^n$ onto $L$.
