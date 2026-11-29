# Proof: eventual quasi-projectivity of fine moduli schemes of ordinary polarized full-level data

Module `Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelQuasiProjectivityProof`. The
theorem

```lean
theorem Langlands.AbelianScheme.PolarizedFiniteLevel.largeLevelQuasiProjectivity :
    LargeLevelQuasiProjectivityStatement
```

proves `LargeLevelQuasiProjectivityStatement` (module `LargeLevelQuasiProjectivityStatement`;
the statement has no universe parameter). Unfolded, the statement is

```lean
∀ (P : Prerequisites.{0}) (g d : ℕ) (_hg : 0 < g) (hd : 0 < d),
  ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (hn : 3 ≤ n) (X : LevelBase n),
    Nonempty (uliftYoneda.{1}.obj X ≅ moduliFunctor P g d n hd hn) →
      QuasiCompact X.toLocalizationSpec ∧
        ∃ (m : ℕ)
          (i : X.obj ⟶
            Langlands.AlgebraicGeometry.ProjectiveSpace (Localization.Away (n : ℤ)) m),
          IsImmersion i ∧
            i ≫ Langlands.AlgebraicGeometry.projectiveSpaceToSpec
              (Localization.Away (n : ℤ)) m = X.toLocalizationSpec
```

In words: for the published prerequisites `P : Prerequisites.{0}` and `0 < g`, `0 < d`, there is
a bound `N` such that for every level `n ≥ N` with `3 ≤ n`, every level base `X` representing
`moduliFunctor P g d n hd hn` is quasi-compact over `Spec ℤ[1/n]` and has an immersion `i` into
a finite projective space over `ℤ[1/n] = Localization.Away (n : ℤ)` lying over the canonical
structure morphism `X.toLocalizationSpec`. The bound depends only on `P`, `g` and `d`, and the
conclusion holds for every representing level base. The theorem has no hypotheses.

The module also proves the intermediate statement `LargeLevelFiniteTypeStatement` (module
`LargeLevelFiniteTypeStatement`): for sufficiently large `n ≥ 3`, every representing level base
is locally of finite type and quasi-compact over `Spec ℤ[1/n]`.

## Proof as implemented

Both theorems are single terms that apply proved reductions of the Library (proved definitions
whose types are implications between statements) to proved statements. Every reduction and
statement below lies in the namespace `Langlands.AbelianScheme.PolarizedFiniteLevel` unless it is
qualified with `Langlands.AlgebraicGeometry.Picard`.

### Finite type: `largeLevelFiniteType`

`largeLevelFiniteType_of_frameChartFiniteType` (module `LargeLevelFiniteTypeChartReduction`) has
type

```lean
FrameChartFiniteTypeStatement → FrameLocusBaseChangeStatement.{0} →
  FrameLocusCoverStatement.{0} → LargeLevelFiniteTypeStatement
```

It identifies each projective frame locus of the universal datum on `X` with the representing
object of the corresponding frame chart, and covers `X` by the finitely many frame loci. Its three
arguments are:

1. `FrameChartFiniteTypeStatement`, from `frameChartFiniteType_of_frameHilbertLocus` (module
   `FrameChartFiniteTypeReduction`) applied to
   - `frameHilbertLocus : FrameHilbertLocusStatement` (module `FrameHilbertLocusProof`), the
     frame-normalized relative form of GIT Proposition 7.3;
   - `cubicBundlePolarizationDetermination.{0}` (module `CubicBundlePolarizationDeterminationProof`);
   - `frameLocusIsoInvariance.{0}` (module `FrameLocusIsoInvarianceProof`);
   - `frameEmbeddingExistence.{0}` (module `FrameEmbeddingExistenceProof`), which is
     `frameEmbeddingExistence_of_cubicFieldEmbedding` applied to `cubicFieldEmbedding`;
   - `frameEmbeddingUniqueness.{0}` (module `FrameEmbeddingUniquenessProof`).
2. `frameLocusBaseChange.{0} : FrameLocusBaseChangeStatement.{0}` (module
   `FrameLocusBaseChangeProof`).
3. `FrameLocusCoverStatement.{0}`, from `frameLocusCover_of_cubicFieldEmbedding` (module
   `FrameLocusCoverReduction`) applied to `cubicFieldEmbedding.{0}` (module
   `CubicFieldEmbeddingProof`, Lefschetz's theorem for the canonical cubic bundle over a field)
   and `frameLocusBaseChange.{0}`.

### Quasi-projectivity: `largeLevelQuasiProjectivity`

1. `largeLevelQuasiProjectivity_of_ample` (module `LargeLevelQuasiProjectivityAmpleReduction`) has
   type
   `Picard.AmpleHQuasiProjectiveStatement.{0} → LargeLevelAmpleStatement →
   LargeLevelQuasiProjectivityStatement`. Its first argument is
   `Langlands.AlgebraicGeometry.Picard.ampleHQuasiProjective.{0}` (module
   `Langlands.AlgebraicGeometry.Picard.AmpleHQuasiProjectiveProof`): a scheme locally of finite
   type over an affine base with an ample line bundle is H-quasi-projective (Stacks Lemma
   29.40.3, Tag 01VS). Ampleness gives quasi-compactness of `X`, hence of
   `X.toLocalizationSpec`, and H-quasi-projectivity gives the immersion `i`.
2. `LargeLevelAmpleStatement` comes from `largeLevelAmple_of_quasiFiniteProjective` (module
   `LargeLevelAmpleQuasiFiniteReduction`), of type
   `Picard.QuasiFiniteAmplePullbackStatement.{0} → LargeLevelFiniteTypeStatement →
   LargeLevelSeparatedStatement → LargeLevelQuasiFiniteProjectiveStatement →
   LargeLevelAmpleStatement`. The ample line bundle is the pullback of `𝒪(1)` along a locally
   quasi-finite morphism to projective space. Its arguments are:
   - `Langlands.AlgebraicGeometry.Picard.quasiFiniteAmplePullback.{0}` (module
     `Langlands.AlgebraicGeometry.Picard.QuasiFiniteAmplePullbackProof`): the pullback of an
     ample line bundle along a quasi-finite separated morphism is ample;
   - `largeLevelFiniteType` from the previous subsection;
   - `LargeLevelSeparatedStatement`, from `largeLevelSeparated_of_datumUniqueness` (module
     `LargeLevelSeparatedDiscreteValuationReduction`) applied to `largeLevelFiniteType` and
     `discreteValuationDatumUniqueness.{0}` (module `DiscreteValuationDatumUniquenessProof`):
     separatedness follows from the discrete valuative criterion, since two data over a discrete
     valuation ring that agree over its fraction field are isomorphic;
   - `LargeLevelQuasiFiniteProjectiveStatement`, from
     `largeLevelQuasiFiniteProjective_of_torsionBrackets` (module
     `LargeLevelQuasiFiniteProjectiveBracketReduction`) applied to `largeLevelFiniteType`,
     `torsionBracketMap : TorsionBracketMapStatement` (module `TorsionBracketMapProof`) and
     `torsionConfigurationDetermination.{0}` (module `TorsionConfigurationDeterminationProof`):
     the `K`-points in a geometric fibre of the torsion bracket map of the universal datum fall
     into finitely many torsion-configuration classes, determination and the representing
     isomorphism make each class a single point, and local finite type turns finite geometric
     fibres into local quasi-finiteness.

The bound of each reduction is a constant, the bound of one input or the maximum of the bounds
of its inputs, computed from `P`, `g` and `d` alone; so the final `N` depends only on `P`, `g`
and `d`.

## Declarations

- `largeLevelFiniteType : LargeLevelFiniteTypeStatement` (theorem).
- `largeLevelQuasiProjectivity : LargeLevelQuasiProjectivityStatement` (theorem).

## Provenance

The target is a derived intermediate statement whose page cites Mumford–Fogarty–Kirwan,
*Geometric Invariant Theory*, 3rd ed., Theorem 7.9 (printed p.139, PDF p.152 of the registered
source `provided-ec58cb66687d0d54d9e39b6ec21281b651fe3a6d039f9b5d099c79791671233f`): for
`n > 6^g·d·√(g!)` the fine moduli scheme exists and is quasi-projective over `Spec ℤ`. The book
derives quasi-projectivity from the GIT quotient of the Hilbert-scheme locus (Theorem 3.8 with
Propositions 7.1, 7.4, 7.6 and Corollary 7.8). The implemented route is different: it obtains an
ample line bundle as the pullback of `𝒪(1)` along the quasi-finite torsion bracket map and then
applies Stacks Lemma 29.40.3 (Tag 01VS). The bound `N` is the one produced by the reductions,
not the book's bound.
