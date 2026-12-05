# Smooth normal crossings compactifications from resolution and principalization

The module `Langlands.AlgebraicGeometry.NormalCrossingsCompactificationReduction`
contains

- `NormalCrossingsCompactificationReductionStatement`, the implication
  `ResolutionOfSingularitiesStatement → PrincipalizationStatement →
  SmoothAffineNormalCrossingsCompactificationStatement`;
- `normalCrossingsCompactificationReduction`, a proof of it;
- `IsStrictNormalCrossingsComplement.isoComp`, the invariance of
  `IsStrictNormalCrossingsComplement` under precomposition with an isomorphism.

The input statements are `ResolutionOfSingularitiesStatement` in
`Langlands.AlgebraicGeometry.ResolutionOfSingularities` (from Kollár's Theorem 36) and
`PrincipalizationStatement` in `Langlands.AlgebraicGeometry.Principalization` (from
Kollár's Theorem 35). This module proves only the implication.

## The statement

`NormalCrossingsCompactificationReductionStatement` says: if
`ResolutionOfSingularitiesStatement` and `PrincipalizationStatement` hold, then every
smooth affine scheme \(X\) over \(\mathbf C\) has an open immersion \(j : X \to R\) over
\(\mathbf C\) into a smooth proper scheme \(R\) over \(\mathbf C\) with
`IsStrictNormalCrossingsComplement j`. This is the derivation of the compactification
used in SGA 1, Exposé XII, proof of Théorème 5.1, step c), from Hironaka's theorems in
the form of Kollár, *Resolution of singularities – Seattle lecture*.

## The lemma `IsStrictNormalCrossingsComplement.isoComp`

Let `e : X ≅ X'` be an isomorphism and `j : X' ⟶ R` a morphism in
`Over (Spec (.of ℂ))` with `IsStrictNormalCrossingsComplement j`. Then
`IsStrictNormalCrossingsComplement (e.hom ≫ j)` holds. The underlying morphism of
`e.hom ≫ j` is `e.hom.left ≫ j.left`, an isomorphism followed by an open immersion,
hence an open immersion, with the same image as `j.left`, so the same local
coordinates serve.

## The proof of `normalCrossingsCompactificationReduction`

Let \(X\) be smooth and affine over \(\mathbf C\), with structure morphism
\(f : X \to \operatorname{Spec} \mathbf C\).

1. **Dense compactification.** \(f\) is separated, quasi-compact and locally of
   finite type, since \(X\) is affine and smooth over \(\mathbf C\). The definition
   `AlgebraicGeometry.denseCompactification f` of the WeilConjectures package (module
   `WeilConjectures.Compactification.Dense`, from Nagata's compactification theorem
   and a dense refinement) factors \(f = g \circ i\) with \(g : Z \to
   \operatorname{Spec} \mathbf C\) proper and \(i : X \to Z\) an open immersion, and
   `denseCompactification_isDense` says that \(i\) is scheme-theoretically dominant.
   As \(f\) is quasi-compact, so is \(i\)
   (`Compactification.quasiCompact_openImmersion`); a quasi-compact
   scheme-theoretically dominant morphism is dominant, so the open image
   \(U = i(X)\) (`c.i.opensRange`) is dense in \(Z\). The open subscheme \(U\) is
   smooth over \(\mathbf C\): its inclusion is the inverse of
   `c.i.isoOpensRange` followed by \(i\), so \(U \to \operatorname{Spec}\mathbf C\) is
   an isomorphism followed by \(f\).
2. **Resolution.** \(Z\), with \(g\), is of finite type over \(\mathbf C\).
   `ResolutionOfSingularitiesStatement` gives a smooth \(P'\) over \(\mathbf C\) and a
   proper \(\pi : P' \to Z\) over \(\mathbf C\). Applied to \(U\), its clauses say that
   \(\pi^{-1}(U) \to U\) is an isomorphism and that \(V = \pi^{-1}(U)\) is dense in
   \(P'\). The structure morphism of \(P'\) is \(g \circ \pi\), which is
   quasi-compact.
3. **Principalization.** `PrincipalizationStatement`, applied to \(P'\) and the dense
   open \(V\), gives a smooth \(R\) over \(\mathbf C\) and a proper
   \(\rho : R \to P'\) over \(\mathbf C\) such that \(\rho^{-1}(V) \to V\) is an
   isomorphism and the inclusion of \(\rho^{-1}(V)\) into \(R\) satisfies
   `IsStrictNormalCrossingsComplement`. The structure morphism of \(R\) is
   \(g \circ \pi \circ \rho\), which is proper.
4. **The open immersion.** The isomorphisms
   \(X \cong U\) (`c.i.isoOpensRange`), the inverse of \(\pi^{-1}(U) \to U\) and the
   inverse of \(\rho^{-1}(V) \to V\) compose to an isomorphism
   \(e_0 : X \to \rho^{-1}(V)\). It is compatible with the maps to
   \(\operatorname{Spec}\mathbf C\), by `morphismRestrict_ι` (twice),
   `Scheme.Hom.isoOpensRange_hom_ι` and \(f = g \circ i\), so `Over.isoMk` makes it an
   isomorphism \(e\) in `Over (Spec (.of ℂ))`. The morphism \(j\) is \(e\) followed by
   the inclusion of \(\rho^{-1}(V)\), and `IsStrictNormalCrossingsComplement.isoComp`
   transfers the predicate from the inclusion to \(j\).

The Markdown of `Langlands.AlgebraicGeometry.NormalCrossingsComplement` derives the
compactification by closing \(X\) up in projective space. The proof here uses Nagata's
compactification instead, so the scheme \(R\) is proper but not necessarily projective
over \(\mathbf C\); properness is what `SmoothAffineNormalCrossingsCompactificationStatement`
asks for.

## Dependencies

- WeilConjectures package (`https://github.com/formal-arithmetic-geometry/weil-conjectures`,
  commit `a25955cde4f85f67bef3149a6efc3efe20c22132`), module
  `WeilConjectures.Compactification.Dense`: `AlgebraicGeometry.denseCompactification`,
  `AlgebraicGeometry.denseCompactification_isDense` and, from
  `WeilConjectures.Compactification.Defs`, the structure
  `AlgebraicGeometry.Compactification` with
  `Compactification.quasiCompact_openImmersion`.
- Mathlib: `morphismRestrict`, `Scheme.Hom.opensRange`, `Scheme.Hom.isoOpensRange`,
  `IsSchemeTheoreticallyDominant`, `IsDominant`.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- Kollár, *Resolution of singularities – Seattle lecture*, arXiv:math/0508332v3:
  literature ID `kollar-resolution-seattle-arxiv-math-0508332v3`, SHA-256
  `b4d7f612cab880d7b7ad5e805ec386f99a3d604944648d6bd11c2a850e97b537`; Theorem 35
  (pp. 24–25) and Theorem 36 (p. 25).
- SGA 1, Exposé XII, proof of Théorème 5.1, step c), printed p. 253 (PDF p. 269):
  literature ID `sga1-arxiv-math-0206203v2`, SHA-256
  `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`.
