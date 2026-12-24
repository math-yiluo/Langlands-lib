# Borel–Serre for inner forms over local fields of characteristic 0, proof

The module `Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteProof` proves

`Langlands.Endoscopy.LocalDuality.innerFormH1Finite : InnerFormH1FiniteStatement`.

So for a finite extension `F` of `ℚ_p`, for `F ≅ ℝ` or for `F ≅ ℂ`, with separable closure `K`,
an affine `F`-group `G` locally of finite type, a central `z : Z → G` and a locally constant
`c : Gal(K/F) → G(K)` with central defect, the locally constant cocycles for the twisted action
`σ ⋆ g = c(σ) σ(g) c(σ)⁻¹` fall into finitely many classes. This is the finiteness of `H¹` of the
inner form defined by `c` (J.-P. Serre, *Galois cohomology*, Springer 1997, III §4.3, Theorem 4,
printed p. 144; V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, §6.4,
Theorem 6.14, printed p. 316).
The statement page `InnerFormH1FiniteStatement.md` explains the relation to these sources.

## Proof

The proof is a single term that composes Library theorems:

- `innerFormH1FiniteReduction : InnerFormTorusNormalizerStatement → InnerFormH1FiniteStatement`
  (module `InnerFormH1FiniteReduction`). This is the cohomological part of Serre's argument
  (III §4.3, proof of Theorem 4). Given the subgroups `N ⊇ C ⊇ T` and `U ≤ C` of `G(K)` listed in
  `InnerFormTorusNormalizerStatement`, it shows that there are finitely many classes.
- `innerFormTorusNormalizerSplit : InnerFormStableTorusStatement →
  TorusPointsStructureStatement → InnerFormTorusNormalizerStatement` (module
  `InnerFormTorusNormalizerSplit`). It obtains these subgroups from the `K`-points `T` of a
  `⋆`-stable maximal torus: `N` is the normalizer of `T` in `G(K)`.
- `InnerFormStableTorusStatement` is `innerFormStableTorusSplit innerFormTwist
  twistedFormStableTorus`. `innerFormTwist` (module `BorelSerreTwist`) gives the inner form `H`
  defined by `c` together with an isomorphism `H_K ≅ G_K` that transports the Galois action to
  `⋆`. `twistedFormStableTorus` (module `TwistedFormStableTorus`) then gives a maximal torus of
  `G_K` whose `K`-points are `⋆`-stable and satisfy Hilbert 90 on small open subgroups of
  `Gal(K/F)`.
- `TorusPointsStructureStatement` is `torusPointsStructureSplit` (module
  `TorusPointsStructureSplit`) applied to four facts about the points of a smooth affine group
  over an algebraically closed field:
  - conjugacy of maximal tori (`Langlands.GroupScheme.maximalTorusPointsConjugacy`);
  - the Cartan subgroup on points: every element of the identity component commuting with `T` is a
    product `t v` with `t ∈ T` and `v` in a nilpotent subgroup `U` with unique `n`-th roots
    (`Langlands.GroupScheme.cartanPointsDecomposition`);
  - the centralizer of `T` has finite index in its normalizer
    (`Langlands.GroupScheme.torusWeylPointsFinite`);
  - divisibility and finite `n`-torsion of torus points
    (`Langlands.GroupScheme.torusRationalPointsDivisible`).

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
