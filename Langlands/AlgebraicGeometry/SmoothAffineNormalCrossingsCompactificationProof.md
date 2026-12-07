# Smooth normal crossings compactifications of smooth affine complex schemes

`Langlands.AlgebraicGeometry.smoothAffineNormalCrossingsCompactification` proves
`Langlands.AlgebraicGeometry.SmoothAffineNormalCrossingsCompactificationStatement`, defined in
`Langlands.AlgebraicGeometry.NormalCrossingsComplement`.

```lean
theorem smoothAffineNormalCrossingsCompactification :
    SmoothAffineNormalCrossingsCompactificationStatement
```

## Statement proved

Every smooth affine scheme \(X\) over \(\mathbf C\) has an open immersion \(j : X \to R\) over
\(\mathbf C\) into a scheme \(R\) that is smooth and proper over \(\mathbf C\), such that the
image of \(j\) is the complement of a strict normal crossings divisor in the sense of
`IsStrictNormalCrossingsComplement`: \(j\) is an open immersion, and every point of \(R\) has an
open neighbourhood \(W\) with functions \(v_1, \dots, v_n\) on \(W\) defining an étale morphism
\(W \to \mathbb A^n_{\mathbf C}\) and a set \(s\) of indices such that the part of the image of
\(j\) inside \(W\) is the locus where \(\prod_{i \in s} v_i\) is invertible. In Lean:

```lean
def SmoothAffineNormalCrossingsCompactificationStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [IsAffine X.left],
    ∃ (R : Over (Spec (.of ℂ))) (_ : Smooth R.hom) (_ : IsProper R.hom) (j : X ⟶ R),
      IsStrictNormalCrossingsComplement j
```

This is the compactification used in SGA 1, Exposé XII, proof of Théorème 5.1, step c)
(printed p. 253), where it is derived from Hironaka's resolution of singularities.

## Proof

The proof is one term:

```lean
normalCrossingsCompactificationReduction resolutionOfSingularities principalization
```

It combines three theorems of the Library.

- `normalCrossingsCompactificationReduction`
  (`Langlands.AlgebraicGeometry.NormalCrossingsCompactificationReduction`) proves
  `NormalCrossingsCompactificationReductionStatement`, the implication
  `ResolutionOfSingularitiesStatement → PrincipalizationStatement →
  SmoothAffineNormalCrossingsCompactificationStatement`. Its proof compactifies \(X\)
  densely by Nagata's theorem (`AlgebraicGeometry.denseCompactification` of the
  WeilConjectures package): an open immersion \(i : X \to Z\) with dense image \(U\) into a
  scheme \(Z\) proper over \(\mathbf C\); the open subscheme \(U\) is smooth over
  \(\mathbf C\). Resolution of singularities, applied to \(Z\), gives a proper
  \(\pi : P' \to Z\) with \(P'\) smooth that restricts to an isomorphism
  \(\pi^{-1}(U) \to U\) and has \(\pi^{-1}(U)\) dense in \(P'\). Principalization, applied to
  \(P'\) and the dense open \(V = \pi^{-1}(U)\), gives a proper \(\rho : R \to P'\) with \(R\)
  smooth that restricts to an isomorphism \(\rho^{-1}(V) \to V\) and makes the inclusion of
  \(\rho^{-1}(V)\) into \(R\) the complement of a strict normal crossings divisor. The scheme
  \(R\) is proper over \(\mathbf C\) as a composite of proper morphisms. The morphism \(j\)
  identifies \(X\) with \(\rho^{-1}(V)\) through \(i\) and the inverses of the two
  restricted isomorphisms, and then includes \(\rho^{-1}(V)\) into \(R\); the lemma
  `IsStrictNormalCrossingsComplement.isoComp` transports the strict normal crossings property
  along that isomorphism. The page of that module gives the details.
- `resolutionOfSingularities` (`Langlands.AlgebraicGeometry.ResolutionOfSingularitiesProof`)
  proves `ResolutionOfSingularitiesStatement`, a consequence over \(\mathbf C\) of Kollár,
  *Resolution of singularities – Seattle lecture*, Theorem 36, clauses (1)–(3), from the
  copy of the Lean library hironaka in `Hironaka/`.
- `principalization` (`Langlands.AlgebraicGeometry.PrincipalizationProof`) proves
  `PrincipalizationStatement`, a consequence over \(\mathbf C\) of Kollár's Theorem 35
  (principalization) with empty divisor \(E\), from the same copy.

The two input theorems are the hypotheses of the implication, so applying
`normalCrossingsCompactificationReduction` to them gives the statement. The theorem uses
only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Imports

The module imports `Langlands.AlgebraicGeometry.NormalCrossingsCompactificationReduction` and
the two bridge modules `Langlands.AlgebraicGeometry.ResolutionOfSingularitiesProof` and
`Langlands.AlgebraicGeometry.PrincipalizationProof`. It does not import the Hironaka copy
directly: under the import rule in `notes/library/roots-and-import-rule.md`, Library files
outside the bridge files take the copy's results through the bridges.

## Sources

- J. Kollár, *Resolution of singularities – Seattle lecture*, arXiv:math/0508332v3,
  Theorem 35 (Principalization), pp. 24–25, and Theorem 36 (Resolution of singularities),
  p. 25.
- A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, arXiv:math/0206203v2,
  Exposé XII, proof of Théorème 5.1, step c), printed p. 253.
