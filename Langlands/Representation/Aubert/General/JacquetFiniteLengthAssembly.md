# Finite length of Jacquet modules from admissibility and finite type

Module `Langlands.Representation.Aubert.General.JacquetFiniteLengthAssembly`.

The theorem
`Langlands.Aubert.General.preservesFiniteLength_jacquetFunctor_of_iwahoriContraction`
is the argument of Renard VI.6.4 for an abstract group. It concludes that the
normalized Jacquet functor `jacquetFunctor h hU` preserves finite length. It
keeps two representation-theoretic hypotheses: finite-length representations of
`G` are admissible, and Howe's criterion holds on `M`. This module proves
neither of them. The module
`Langlands.Representation.Aubert.General.DynamicJacquetFiniteLengthProof`
supplies them for the dynamic parabolics of connected reductive groups over
nonarchimedean local fields.

## Statement

Let `G : Type uG` be a group with a topology, locally compact and nonarchimedean
(`LocallyCompactSpace G`, `NonarchimedeanGroup G`). Let `P`, `M`, `U` be
subgroups with `h : IsSemidirectDecomposition P M U` (so `P = M ⋉ U`), and let
`hU : IsClosed (U : Set G)`. The theorem assumes:

- the space of classes `Induction.LeftQuotient P`, with its quotient topology,
  is compact;
- `hbasis : Jacquet.HasIwahoriContractionBasis U M Ubar` for some subgroup
  `Ubar`. For every open subgroup `L` of `M` (subspace topology) this gives a
  compact open subgroup `K` of `G` with `K ∩ M ≤ L` and an element `g ∈ M` such
  that `K` has the Iwahori factorization `K = (K ∩ Ubar)(K ∩ M)(K ∩ U)` and `g`
  contracts in the sense of `Jacquet.IsIwahoriContraction`;
- `hinput`: every finite-length `A : SmoothRep.{0, uG, uV} ℂ G` is admissible;
- `hhowe`: every admissible `B : SmoothRep.{0, uG, uV} ℂ M` whose module is
  finitely generated over `MonoidAlgebra ℂ M` has finite length.

The conclusion is `SmoothRep.PreservesFiniteLength (jacquetFunctor.{uG, uV} h hU)`.
So for every finite-length smooth complex representation `A` of `G`, the
normalized Jacquet module `(jacquetFunctor h hU).obj A`, a smooth representation
of `M` carried in the same universe `uV`, has finite length over `ℂ[M]`. The
universes `uG` and `uV` are independent.

## Proof

Fix a finite-length `A`. The proof applies `hhowe` to `(jacquetFunctor h hU).obj A`
and supplies its two hypotheses:

1. **Admissibility** (Corollaire of VI.6.1). `hinput A hA` makes `A` admissible.
   Then `Langlands.Aubert.General.isAdmissible_jacquetFunctor_obj_of_iwahoriContraction`
   (module `Langlands.Representation.Aubert.General.JacquetAdmissibility`) makes the
   Jacquet module admissible. That theorem removes the modulus twist, which has an
   open kernel, and applies `Jacquet.isAdmissible_action_of_iwahoriContraction`
   (module `Langlands.Representation.Jacquet.IwahoriContractionAdmissibility`) to
   the coinvariant action. This is the Jacquet lemma for compact open subgroups
   with an Iwahori factorization and a contracting element.
2. **Finite type** (VI.1.3).
   `JacquetFiniteGeneration.finite_of_hasFiniteLength_of_compactQuotient`
   (module `Langlands.Representation.Aubert.General.JacquetFiniteGeneration`)
   proves that the Jacquet module is finitely generated over `ℂ[M]`. Finite
   length makes the module of `A` Noetherian over `ℂ[G]`, hence finitely
   generated. Compactness of `Induction.LeftQuotient P` then gives finite
   generation of the Jacquet module by `JacquetFiniteGeneration.finite_of_compactQuotient`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version
dated 9 July 2026 (source id
`renard-2026-representations-groupes-reductifs-padiques`), VI.6.4, printed
p. 179 (PDF p. 185). There `r^G_P` preserves finite length "as a consequence of
Howe's theorem VI.6.3, of Theorem VI.1.3 and of the Corollaire of VI.6.1". The
Corollaire of VI.6.1 is on printed p. 176, and VI.1.3 on printed p. 136. This
theorem follows that argument. Renard's two uses of VI.6.3 (finite length gives
admissibility on `G`, and finite type with admissibility gives finite length on
`M`) appear here as the hypotheses `hinput` and `hhowe`.
