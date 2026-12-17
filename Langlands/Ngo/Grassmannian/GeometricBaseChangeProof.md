# Proof: the affine Grassmannian after extension to an algebraically closed field

`Langlands.Ngo.grassmannianGeometricBaseChange` proves
`Langlands.Ngo.GrassmannianGeometricBaseChangeStatement` (Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.1, p. 39): for a finite field
\(k\), a finite extension \(K/k\), an algebraically closed extension \(L\)
of \(k\) and a group scheme \(G\) over \(\operatorname{Spec} K[[t]]\), the
functor \(A \mapsto \operatorname{Gr}_G(K \otimes_k A)\) on commutative
\(L\)-algebras is identified, naturally in \(A\), with the product over the
\(k\)-embeddings \(\sigma : K \to L\) of the Grassmannians
\(\operatorname{Gr}_{G_\sigma}(A)\), where \(G_\sigma\) is the base change of
\(G\) along \(\operatorname{Spec} L[[t]] \to \operatorname{Spec} K[[t]]\)
given by \(\sigma\) on coefficients.

## The maps

For \(\sigma : K \to L\) over \(k\) and a commutative \(L\)-algebra \(A\),
`GeometricBaseChange.etaApp σ A` is the map of \(K\)-algebras
\[
K \otimes_k A \to A_\sigma,\qquad x \otimes a \mapsto \sigma(x)\,a,
\]
where \(A_\sigma\) is \(A\) viewed as a \(K\)-algebra through \(\sigma\)
(`GrassmannianRestrict.resσ`). It is natural in \(A\)
(`GeometricBaseChange.eta σ`, a natural transformation from restriction to
\(k\) followed by `CommAlgCat.extendScalars k K` to `resσ σ`). The map
\(\pi_\sigma\) of the statement is the composite of
\(\operatorname{Gr}_G(\eta_\sigma)\) with the natural transformation
`GrassmannianRestrict.comparison σ G` from
\(\operatorname{Gr}_G((-)_\sigma)\) to \(\operatorname{Gr}_{G_\sigma}\).

## Bijectivity

Fix \(A\). The map of the statement factors as
\[
\operatorname{Gr}_G(K \otimes_k A) \to \prod_\sigma \operatorname{Gr}_G(A_\sigma)
\to \prod_\sigma \operatorname{Gr}_{G_\sigma}(A).
\]

- Since \(k\) is finite, it is perfect, so the finite extension \(K/k\) is
  separable; instance search finds `Algebra.IsSeparable k K` through
  Mathlib's `PerfectField.ofFinite`, `Algebra.IsAlgebraic.of_finite` and
  `Algebra.IsAlgebraic.isSeparable_of_perfectField`, and
  `FiniteDimensional k K` is the hypothesis `Module.Finite k K`. The
  \(k\)-algebra structure on \(A\) is the one through \(L\)
  (`SmoothNormalizer.resAlgebra`), so that \(k \to L \to A\) is a scalar
  tower. By `FieldTheory.EmbeddingTensor.evalTensor_pi_bijective`, the maps
  \(\eta_\sigma\) identify \(K \otimes_k A\) with \(\prod_\sigma A_\sigma\)
  (`GeometricBaseChange.etaApp_pi_bijective`). The set of embeddings is
  finite, so `Loop.bijective_mapGrassmannian_of_bijective` shows that the
  first map is bijective.
- The second map is the product of the components of
  `GrassmannianRestrict.comparison`, each bijective by
  `GrassmannianRestrict.comparison_bijective`.

The composite of the two bijections is the map of the statement, so the
theorem follows (`Function.Bijective.comp` with
`Function.Bijective.piMap`).

## Modules used

Besides the statement module
`Langlands.Ngo.Grassmannian.GeometricBaseChange`, the proof rests on four
modules, each with its own Markdown page; it imports the first, third and
fourth, and the third imports the second:

- `Langlands.FieldTheory.EmbeddingTensorDecomposition`: the decomposition
  \(K \otimes_k A \cong \prod_\sigma A\) for \(K/k\) finite separable and
  \(L\) algebraically closed.
- `Langlands.GroupScheme.Descent.DisjointTorsors`: fppf torsors and their
  equivariant isomorphisms over a base decomposed as a disjoint union are
  glued from those over the pieces.
- `Langlands.GroupScheme.Loop.GrassmannianProduct`: for a finite product
  decomposition \(B \cong \prod_i C_i\) of coefficient algebras,
  \(\operatorname{Gr}_G(B) \to \prod_i \operatorname{Gr}_G(C_i)\) is
  bijective; it uses the previous module on the disc
  \(\operatorname{Spec} B[[t]] \cong \coprod_i \operatorname{Spec} C_i[[t]]\).
- `Langlands.GroupScheme.Loop.GrassmannianRestrict`: the natural
  bijection between \(\operatorname{Gr}_G\) of an \(L\)-algebra viewed as a
  \(K\)-algebra through \(\sigma\) and \(\operatorname{Gr}_{G_\sigma}\).

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
