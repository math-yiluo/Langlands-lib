# The Picard comparison for a normalized fixed Weil group

This is a reduction of the geometric comparison in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.8, pp. 48–49, in particular Lemma 3.8.1.
Write \(R=K[[t]]\), \(F=K((t))\), with \(K\) algebraically closed.
Take a finite free \(R\)-algebra \(C\) with étale generic fibre, a finite
group \(W\) of order invertible in \(K\) acting on \(C\) and on a finite
free character lattice \(X\), and a smooth affine commutative group \(G\)
over \(R\). Suppose \(G\) maps on affine points to the \(W\)-fixed Weil
restriction of the split torus with characters \(X\) along \(C/R\), by a
comparison invertible on \(F\)-algebras.

`IntegralModel.hasNormalizedPicard` proves `HasNormalizedPicard` under
`BranchExtensionStatement` and `PicardKernelStatement`. The first input
concerns the extension of branches under algebraically closed coefficient
field extension. The second gives the affine kernel and its dimension for
a generically invertible homomorphism of smooth affine commutative groups.

The proof uses `normalizedNeron` to obtain the fixed Weil description on
the normalization, the finite type Néron property, the maximal bounded
subgroup and a valuation with this kernel. The homomorphism to that model
is induced by pulling character values to the normalization. Its generic
fibre composed with the model identification is the identity.

* `Loop.PicardQuotient` uses extension of structure group for the actual
  contracted product laws. Its map is surjective on points over every
  algebraically closed extension by comparison with loop cosets. The
  kernel is represented on affine tests by a commutative affine group of
  finite type. Its dimension is the colength of the map on Lie modules.
* For any ind-scheme presentations, the geometric map is continuous and
  the source dimension equals the kernel dimension. The proof uses
  descent of Laurent units to deduce constancy on integral domains for
  the target and applies `KernelPresentation.dim_eq`.
* `Loop.ValuationTopology` gives dimension zero and a topological group
  isomorphism of geometric classes with a finite product of discrete
  copies of \(\mathbb Z\) for every target presentation by finite type
  stages. Descent gives discreteness, and the valuation quotient identifies
  the class of a rational loop with the valuation of the rational point.

The assertions about presentations apply to any given such presentations.
The calculation of the Lie colength in terms of cameral tensors is separate.
