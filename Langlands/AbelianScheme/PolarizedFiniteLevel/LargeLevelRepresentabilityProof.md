# Proof: eventual fine representability of ordinary polarized full-level moduli

Module `Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelRepresentabilityProof`. The
theorem

```lean
theorem Langlands.AbelianScheme.PolarizedFiniteLevel.largeLevelRepresentability :
    LargeLevelRepresentabilityStatement
```

proves `LargeLevelRepresentabilityStatement` (module `LargeLevelRepresentabilityStatement`; the
statement has no universe parameter). Unfolded, the statement is

```lean
∀ (P : Prerequisites.{0}) (g d : ℕ) (_hg : 0 < g) (hd : 0 < d),
  ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (hn : 3 ≤ n),
    ∃ (X : LevelBase n)
      (π : X.obj ⟶ Spec (CommRingCat.of (Localization.Away (n : ℤ)))),
      QuasiCompact π ∧
      (∃ (m : ℕ)
        (i : X.obj ⟶
          Langlands.AlgebraicGeometry.ProjectiveSpace (Localization.Away (n : ℤ)) m),
        IsImmersion i ∧
          i ≫ Langlands.AlgebraicGeometry.projectiveSpaceToSpec
            (Localization.Away (n : ℤ)) m = π) ∧
      Nonempty (CategoryTheory.uliftYoneda.{1}.obj X ≅ moduliFunctor P g d n hd hn)
```

In words: for the published prerequisites `P : Prerequisites.{0}` and natural numbers `g d`
with `0 < g` and `0 < d`, there is a bound `N` such that for every level `n` with `N ≤ n` and
`3 ≤ n` there are a level base `X` (a locally noetherian scheme on which `n` is a unit), a
quasi-compact morphism `π` from `X` to `Spec ℤ[1/n]`, an immersion `i` of `X` into a finite
projective space over `ℤ[1/n] = Localization.Away (n : ℤ)` lying over `π`, and a natural
isomorphism between the functor of points of `X` on the level base category and the ordinary
polarized full-level moduli functor `moduliFunctor P g d n hd hn` (actual polarized isomorphism
classes of abelian schemes of dimension `g` with a polarization of degree `d²` and an ordered
full level-`n` structure). So `X` is a quasi-projective fine moduli scheme over `Spec ℤ[1/n]`.
The theorem has no hypotheses; the scheme, the morphism `π`, the embedding and the natural
isomorphism are all constructed in the proof.

The module also proves the intermediate statement `LargeLevelChartCoverStatement` (module
`LargeLevelChartCoverStatement`) as the theorem `largeLevelChartCover`: for sufficiently large
`n ≥ 3` the moduli functor is covered by a family of open charts
(`LevelBase.IsOpenChart`, `LevelBase.IsOpenChartCover`, module `LevelBaseZariski`) whose sources
are level bases.

## Proof as implemented

Both theorems are single terms that apply proved reductions of the Library (proved definitions
whose types are implications between statements) to proved statements. Every declaration below
lies in the namespace `Langlands.AbelianScheme.PolarizedFiniteLevel`.

### Open chart cover: `largeLevelChartCover`

`largeLevelChartCover_of_frameCharts` (module `LargeLevelChartCoverReduction`) has type

```lean
FrameChartRepresentabilityStatement → FrameLocusBaseChangeStatement.{0} →
  FrameLocusCoverStatement.{0} → LargeLevelChartCoverStatement
```

It indexes the charts by the families `ρ` of `6^g·d + 1` level coefficient tuples; the chart for
`ρ` is the level base representing the subfunctor of classes whose frame locus for `ρ` is the
whole base, the open of a class is its frame locus, and base change of frame loci identifies
membership in the chart after a base change with the base change landing in the frame locus.
Its arguments are:

1. `frameChartRepresentability : FrameChartRepresentabilityStatement` (module
   `FrameChartRepresentabilityProof`): for every level `n ≥ 3` and every `ρ`, the classes of
   data whose frame locus for `ρ` is everything form a subfunctor represented by a level base.
2. `frameLocusBaseChange.{0} : FrameLocusBaseChangeStatement.{0}` (module
   `FrameLocusBaseChangeProof`): the frame locus of a pulled-back datum is the preimage of the
   frame locus.
3. `FrameLocusCoverStatement.{0}`, from `frameLocusCover_of_cubicFieldEmbedding` (module
   `FrameLocusCoverReduction`) applied to `cubicFieldEmbedding.{0}` (module
   `CubicFieldEmbeddingProof`, Lefschetz's theorem for the canonical cubic bundle over a field)
   and `frameLocusBaseChange.{0}`: for `n` larger than the explicit bound
   `(cubicProjectiveDimension g d + 1) * (6 ^ g * d * g!)`, every point of every base lies in
   the frame locus of some `ρ`.

The bound of `largeLevelChartCover` is the bound of the frame-locus cover.

### Fine representability: `largeLevelRepresentability`

`largeLevelRepresentability_of_eventualSheaf` (module
`LargeLevelRepresentabilityEventualReduction`) has type

```lean
LevelBaseOpenChartGluingStatement → EventualModuliZariskiSheafStatement →
  LargeLevelChartCoverStatement → LargeLevelQuasiProjectivityStatement →
  LargeLevelRepresentabilityStatement
```

For given `P`, `g`, `d` it takes the maximum `N` of the bounds of the eventual sheaf property,
the chart cover and quasi-projectivity. For `n ≥ N` with `3 ≤ n` it glues the open charts of
the cover into a level base `Y` with a natural isomorphism `e` from its functor of points to the
moduli functor, and then applies quasi-projectivity to `Y` and `e`, with
`π = Y.toLocalizationSpec`. Its arguments are:

1. `levelBaseOpenChartGluing : LevelBaseOpenChartGluingStatement` (module
   `LevelBaseOpenChartGluingProof`): a Zariski sheaf on the level base category covered by open
   charts from level bases is represented by a level base obtained by gluing them (Stacks
   Project, Lemma 26.15.4, Tag 01JJ).
2. `eventualModuliZariskiSheaf : EventualModuliZariskiSheafStatement` (module
   `EventualModuliZariskiSheafProof`): for sufficiently large `n ≥ 3` the moduli functor is a
   Zariski sheaf on the level base category. It is
   `eventualModuliZariskiSheaf_of_cubicFieldEmbedding` applied to `cubicFieldEmbedding.{0}`.
3. `largeLevelChartCover : LargeLevelChartCoverStatement`, from the previous subsection.
4. `largeLevelQuasiProjectivity : LargeLevelQuasiProjectivityStatement` (module
   `LargeLevelQuasiProjectivityProof`): for sufficiently large `n ≥ 3` every level base
   representing the moduli functor is quasi-compact over `Spec ℤ[1/n]` and has an immersion over
   `Spec ℤ[1/n]` into a finite projective space.

The final bound `N` is the maximum of the bounds of `eventualModuliZariskiSheaf`,
`largeLevelChartCover` and `largeLevelQuasiProjectivity`, and depends only on `P`, `g` and `d`.
The axioms of `largeLevelRepresentability` are `propext`, `Classical.choice` and `Quot.sound`.

## Declarations

- `largeLevelChartCover : LargeLevelChartCoverStatement` (theorem).
- `largeLevelRepresentability : LargeLevelRepresentabilityStatement` (theorem).

## Provenance

The target cites Mumford–Fogarty–Kirwan, *Geometric Invariant Theory*, 3rd ed. (1994),
Definitions 7.1–7.3 (printed p.129, PDF p.142) and Corollary 7.8 and Theorem 7.9 (printed
p.139, PDF p.152) of the registered source
`provided-ec58cb66687d0d54d9e39b6ec21281b651fe3a6d039f9b5d099c79791671233f`: for
`n > 6^g·d·√(g!)` the ordinary polarized full-level moduli functor has a quasi-projective fine
moduli scheme. The book obtains that scheme as the quotient by `PGL(m+1)` of the Hilbert-scheme
locus `H_{g,d,n}` of linearly rigidified data, using the `PGL(m+1)`-linear morphism of
Corollary 7.8 to stable points (the proof of Theorem 7.9 cites Theorem 3.8, Propositions 7.1,
7.4, 7.6 and Corollary 7.8). The implemented route is different: it represents frame charts, in which the
level sections normalize the cubic embedding, glues them along the Zariski sheaf property, and
proves quasi-projectivity of the glued scheme separately, through an ample line bundle pulled
back along a quasi-finite morphism to projective space (see the page of
`LargeLevelQuasiProjectivityProof`). The bound `N` is the one produced by these reductions, not
the book's bound.
