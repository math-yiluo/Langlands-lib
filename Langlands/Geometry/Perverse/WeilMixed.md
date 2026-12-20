# Mixed Weil complexes and localization

Fix a finite field $k$, a prime $\ell$ invertible in $k$ and an embedding
$\iota:\overline{\mathbf Q}_\ell\to\mathbf C$. For a $k$-scheme $X$ locally
of finite type, `WeilMixed ι` is the property of a bounded constructible
Weil complex $K$ that some real $w$ bounds its weights from above. For
each $b$, the ordinary cohomology sheaf $H^b K$ must admit a finite
filtration by punctually $\iota$-pure quotients of real weights at most
$w+b$. The same $w$ serves in every degree. This uses the convention of
`WeilWeights` and the filtration predicate in
`WeilConjectures.DeligneLaumon.Reduction.Weights`.

`WeilMixedStatement` packages the following consequences for quasi-separated
$X$ of finite type over $k$.

* The mixed complexes form a triangulated subcategory stable under retracts.
* For a quasi-compact open immersion $j:U\to X$ and a closed immersion
  $i:Z\to X$ with complementary images, $K$ is mixed if and only if both
  $j^*K$ and $i^*K$ are mixed. The closed subscheme need not be reduced.
* For a separated morphism $f:X\to Y$ of finite type to a separated
  finite type $k$-scheme, $Rf_!$ carries mixed complexes to mixed complexes.

These are consequences of upper weight bounds, localization and the
compact direct image estimate in `DeligneLaumon.Reduction.DirectImage`.
They adapt parts of the mixed formalism of Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, Astérisque 100 (1982), §§5.1.8–5.1.13, pp. 126–128,
to a single embedding and real weights. No lower weight bound or stability
under duality is assumed.
