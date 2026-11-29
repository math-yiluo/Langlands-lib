# Proof: representability of the projective frame charts of ordinary polarized moduli

Module `Langlands.AbelianScheme.PolarizedFiniteLevel.FrameChartRepresentabilityProof`. The
theorem

```lean
theorem Langlands.AbelianScheme.PolarizedFiniteLevel.frameChartRepresentability :
    FrameChartRepresentabilityStatement
```

proves `FrameChartRepresentabilityStatement` (module `FrameChartRepresentabilityStatement`),
with no hypotheses beyond those of the statement. Unfolded, the statement is

```lean
∀ (P : Prerequisites.{0}) (g d n : ℕ) (hd : 0 < d) (hn : 3 ≤ n)
  (ρ : Fin (cubicProjectiveDimension g d + 2) → Fin (2 * g) → ZMod n),
  ∃ (X : LevelBase n) (a : uliftYoneda.{1}.obj X ⟶ moduliFunctor P g d n hd hn),
    (∀ T : (LevelBase n)ᵒᵖ, Function.Injective (a.app T)) ∧
      ∀ (T : LevelBase n) (b : Datum P T.obj g d n),
        b.classOf ∈ Set.range (a.app (op T)) ↔ b.frameLocus ρ = ⊤
```

In words: for the prerequisites `P`, natural numbers `g d n` with `0 < d` and `3 ≤ n`, and a
family `ρ` of `6^g·d + 1` level coefficient tuples, there are a level base `X` and a natural
transformation `a` from the functor of points of `X` to the ordinary polarized full-level
moduli functor whose components are injective, and whose image at a level base `T` consists
exactly of the classes of the data over `T` whose frame locus for `ρ` (module `FrameLocus`) is
all of `T`. So the subfunctor of classes for which the torsion points `ρ` form a projective
frame of the cubic direct image everywhere is represented by `X`.

## Proof as implemented

The proof is a single term. The proved definition
`frameChartRepresentability_of_frameHilbertLocus` (module `FrameChartRepresentabilityReduction`)
has type

```lean
FrameHilbertLocusStatement → CubicBundlePolarizationDeterminationStatement.{0} →
  FrameLocusBaseChangeStatement.{0} → FrameLocusIsoInvarianceStatement.{0} →
  FrameEmbeddingExistenceStatement.{0} → FrameEmbeddingUniquenessStatement.{0} →
  FrameChartRepresentabilityStatement
```

and is applied to the Library's proofs of its six inputs:

1. `frameHilbertLocus : FrameHilbertLocusStatement` (module `FrameHilbertLocusProof`): let
   `S` be a locally noetherian scheme with a closed subscheme of relative projective `m`-space
   over `S`, flat and locally of finite presentation over `S`, and integral projective points
   indexed by the level coefficient tuples. Then an immersion `j` from a level base carries a
   datum with frame locus `⊤` and a frame-normalized cubic embedding of it realizing the
   pullback of the family along `j`, and every morphism from a level base along which the
   pullback of the family is so realized factors through `j`;
2. `cubicBundlePolarizationDetermination.{0}` (module
   `CubicBundlePolarizationDeterminationProof`): over a locally noetherian base, an
   isomorphism of the abelian schemes of two data that carries the cubic bundle of one to the
   cubic bundle of the other up to a twist by a line bundle from the base carries the
   polarization of the one to the polarization of the other;
3. `frameLocusBaseChange.{0}` (module `FrameLocusBaseChangeProof`): over a locally noetherian
   base, the frame locus of a pulled-back datum is the preimage of the frame locus;
4. `frameLocusIsoInvariance.{0}` (module `FrameLocusIsoInvarianceProof`): polarized-isomorphic
   data have the same frame locus;
5. `frameEmbeddingExistence.{0}` (module `FrameEmbeddingExistenceProof`): over a locally
   noetherian base, a datum whose frame locus is the whole base has a frame-normalized cubic
   embedding into relative projective `cubicProjectiveDimension g d`-space;
6. `frameEmbeddingUniqueness.{0}` (module `FrameEmbeddingUniquenessProof`): a datum whose frame
   locus is the whole base has at most one frame-normalized cubic embedding.

The reduction (described in `FrameChartRepresentabilityReduction.md`) takes the classifying
family of `exists_relativeProjectiveFamily_classifying` (module `HilbertClassifying`), restricts
it along the immersion given by the first input, shows that the resulting datum is a universal
frame datum (`IsUniversalFrameDatum`, module `FrameChartUniversalDatum`) and converts it into
the natural transformation of the statement with `frameChart_of_isUniversalFrameDatum`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Declarations

- `frameChartRepresentability : FrameChartRepresentabilityStatement` (theorem).

## Provenance

D. Mumford, J. Fogarty and F. Kirwan, *Geometric Invariant Theory*, 3rd enlarged edition (1994),
registered as `provided-ec58cb66687d0d54d9e39b6ec21281b651fe3a6d039f9b5d099c79791671233f` (PDF
page = printed page + 13), Chapter 7, §2: Definitions 7.5 and 7.6, printed p. 130 (PDF page
143), linearly rigidified data; Proposition 7.3 and its proof, printed pp. 132–134 (PDF pages
145–147), the representation of the functor of linearly rigidified data by a locally closed
subscheme of a Hilbert scheme with sections. Here the linear rigidification is the one fixed
by the frame of torsion points `ρ`, so the quotient by `PGL(m+1)` of the source is replaced by
the frame normalization, as described in `FrameChartRepresentabilityStatement.md`.
