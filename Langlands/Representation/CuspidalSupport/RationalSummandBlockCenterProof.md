# Proof of Renard VI.4.5: the center of M(G)[π] is the center of End(ind_{⁰G}^G ρ)

`Langlands.CuspidalSupport.rationalSummandBlockCenter` proves exactly the
published `Langlands.CuspidalSupport.RationalSummandBlockCenterStatement.{uF, uV}`
(module `Langlands.Representation.CuspidalSupport.RationalSummandBlockCenterStatement`,
[statement](RationalSummandBlockCenterStatement.md)), with the field universe `uF`
and the carrier universe `uV` independent and arbitrary.

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.4.5, the
isomorphism Z ≃ Z[π] (φ ↦ z_φ), printed p.160 / PDF p.166; the Theorem of VI.4.1,
printed pp.150–151 / PDF pp.156–157; A.X, printed p.269 / PDF p.275.

## What is proved

Under every premise of the statement (an arbitrary nonarchimedean local field `F`,
a connected reductive `G` over `F`, a maximal split torus `i`, a generic
cocharacter `ν`, explicit `StandardCocharacterStatement`, relative-root-system and
standard-unipotent-closedness premises, local compactness, the nonarchimedean group
property and Hausdorffness of `H = G(F)`): let `π` be an irreducible smooth complex
representation of `H`, cuspidal in the sense of `Aubert.General.IsCuspidal`, `ρ` an
irreducible smooth representation of `H⁰ = Plancherel.rationalCommonNormKernel G`
(Renard's `⁰G`) and `j : ρ ⟶ SmoothRep.restrictSubgroup H⁰ π` injective. Then the
compact induction `I` of `ρ` (Renard's `Π`) lies in
`RationalInertiaBlock G (rationalInertiaBaseLift G π)` (Renard's `M(G)[π]`), and there
is a ring isomorphism `e : CatCenter (block) ≃+* Subalgebra.center ℂ (End I)` with
`e z = End.of (z.app ⟨I, hmem⟩).hom` for every `z`: `e` is evaluation at `Π`.

The theorem has no hypotheses of its own; no admissibility, compactness,
finite-dimensionality, splitness, characteristic, finite-length or countability
premise is added. The axioms used are `propext`, `Classical.choice` and
`Quot.sound`.

## Proof

The Lean term is one application:

```
rationalSummandBlockCenter_of_homEquivalence rationalSummandHomEquivalence.{uF, uV}
```

- `rationalSummandHomEquivalence` (module `RationalSummandHomEquivalenceProof`,
  [Markdown](RationalSummandHomEquivalenceProof.md)) proves the Theorem of VI.4.1,
  `RationalSummandHomEquivalenceStatement.{uF, uV}`: for the same data, `I` lies in
  the block, and `preadditiveCoyonedaObj ⟨I, hmem⟩`, the functor `Hom(Π, •)` from the
  block to right `End ⟨I, hmem⟩`-modules, is an equivalence.
- `rationalSummandBlockCenter_of_homEquivalence` (module
  `RationalBlockCenterReduction`, [Markdown](RationalBlockCenterReduction.md))
  derives `RationalSummandBlockCenterStatement.{uF, uV}` from
  `RationalSummandHomEquivalenceStatement.{uF, uV}`.

Inside the reduction, after the premises are introduced and the instances fixed by
the statement are recreated, the VI.4.1 Theorem gives block membership `hmem` and the
equivalence. An equivalence is full and faithful, and the reduction takes
`e = rationalInertiaBlockCenterEquiv G (rationalInertiaBaseLift G π) ⟨I, hmem⟩`,
the composite of two ring isomorphisms:

1. `Langlands.Renard.generatorCenterEquiv` (module
   `Langlands.CategoryTheory.Renard.GeneratorCenter`): for an object `P` of a
   preadditive category whose functor `preadditiveCoyonedaObj P` is full and
   faithful, evaluation `z ↦ z.app P` is a ring isomorphism from `CatCenter` onto
   the center of `End P`. The value is central by naturality of `z` along
   endomorphisms of `P`; evaluation is additive and multiplicative because both
   rings multiply by reverse composition. Injectivity: if `z.app P = w.app P`,
   naturality gives `f ≫ z.app X = f ≫ w.app X` for every `f : P ⟶ X`, and
   faithfulness of the Hom functor gives `z.app X = w.app X`. Surjectivity: for
   `c` central in `End P`, the component at `X` is the preimage under the full Hom
   functor of the module map `f ↦ c ≫ f` (linear over `(End P)ᵐᵒᵖ` because `c` is
   central); naturality is checked after applying the faithful Hom functor, and
   the component at `P` is `c`.
2. The ring isomorphism `rationalInertiaBlockEndRingEquiv` between `End` of an object
   in the full subcategory and `End` of its underlying representation (forgetting
   block membership), restricted to centers by `Subring.centerCongr`. The subring
   center of `End I` and the underlying ring of `Subalgebra.center ℂ (End I)` agree
   definitionally.

The forward map of `e` sends `z` to `End.of (z.app ⟨I, hmem⟩).hom` by definition,
so the evaluation clause holds by `rfl`.

## Correspondence with Renard

Renard obtains the isomorphism from the equivalence of VI.4.1 and the Example of
A.X (the center of a module category is the center of the ring), with Z the center
of A = H(N, ρ). The Lean proof uses the center of R = `End Π` and proves directly,
for a full and faithful Hom functor, that evaluation at `Π` is an isomorphism of
centers; essential surjectivity of the equivalence is not used. Renard's map
φ ↦ z_φ is the inverse of `e`, transported along R ≃ A (the separate VI.4.2
statement, not used here). Renard's `ρ` is a summand of `Res π`; the statement and
the proof take any irreducible `ρ` with an injective equivariant map into `Res π`.
