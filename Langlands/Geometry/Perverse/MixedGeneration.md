# Generation of mixed Weil complexes by punctually pure sheaves

Fix a finite field $k$, a prime $\ell$ invertible in $k$, an embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$ and a scheme $X$ locally
of finite type over $k$. Let $K$ be a bounded constructible Weil complex
on $X$. Regard ordinary Weil sheaves as complexes in degree zero.

`MixedGenerationStatement` asserts that any strictly full triangulated
subcategory containing every ordinary cohomology sheaf of $K$ contains
$K$. Here a subcategory is specified by an object property stable under
isomorphisms, containing zero and closed under shifts and extensions in
distinguished triangles.

The statement gives two characterizations of `WeilMixed` for $K$.

* Every $H^b K$ is $\iota$-mixed as a Weil sheaf. Each sheaf may have
  its own upper weight bound.
* Every strictly full triangulated subcategory containing all punctually
  $\iota$-pure Weil sheaves of all real weights contains $K$.

This is a derived criterion using ordinary truncation and the finite
filtrations in `WeilSheaf.IsMixed`. It uses the mixed formalism of
Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100
(1982), §§5.1.8–5.1.13, pp. 126–128, adapted to Weil complexes for a
single embedding and real weights. The generating sheaves need not be
lisse.
