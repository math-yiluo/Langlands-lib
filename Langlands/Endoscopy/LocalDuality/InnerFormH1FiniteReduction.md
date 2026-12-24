# Borel–Serre for inner forms from the torus normalizer

`Langlands.Endoscopy.LocalDuality.innerFormH1FiniteReduction :
InnerFormH1FiniteReductionStatement` proves that
`InnerFormTorusNormalizerStatement` implies `InnerFormH1FiniteStatement`
(J.-P. Serre, *Galois cohomology*, Springer 1997, III §4.3, Theorem 4).

## Proof

Fix the data of `InnerFormH1FiniteStatement`: `F`, a separable closure `K`,
the case hypothesis on `F`, `G`, `z : Z ⟶ G` central and a locally constant
`c : Gal(K/F) → G(K)` with central defect.

1. `F` has characteristic `0`: in the nonarchimedean case by hypothesis, and if
   `F ≅ ℝ` or `F ≅ ℂ` because the inverse ring isomorphism is injective
   (`charZero_of_injective_ringHom`).
2. `InnerFormTorusNormalizerStatement`, applied to these data, gives subgroups
   `N`, `C`, `T`, `U` of `G(K)` with all the clauses listed there.
3. `Langlands.GroupTheory.ContinuousH1.hasFiniteH1_of_torusNormalizer`
   (module `Langlands.GroupTheory.ContinuousH1Finiteness`) applies to the
   twisted action `InnerFormGalois.innerAct z c hz hc` (module
   `Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois`), whose value at
   `σ` on `g` is definitionally `c(σ) σ(g) c(σ)⁻¹`, so that the clauses of the
   statement are its hypotheses as they stand. Its two remaining hypotheses
   are
   * property (F), `InnerFormGalois.hasFiniteCocycles F K hF`, from
     `Langlands.LocalField.finiteContinuousGaloisCocycles` in the
     nonarchimedean case and from the finiteness of `Gal(K/F)` in the
     archimedean cases;
   * smoothness of the twisted action, `InnerFormGalois.innerAct_isSmooth`,
     because `c` is locally constant and each `K`-point of the affine group
     `G` of finite type is fixed by an open subgroup.
4. The resulting `HasFiniteH1 (innerAct z c hz hc)` is the conclusion of
   `InnerFormH1FiniteStatement` (`InnerFormGalois.conclusion_of_hasFiniteH1`).

The argument inside `hasFiniteH1_of_torusNormalizer` is described in
`Langlands/GroupTheory/ContinuousH1Finiteness.md`: reduction to `N` by
Springer's lemma, dévissage along `C ⊴ N` (finite quotient) and `T ⊴ C`
(quotient isomorphic to `U`, nilpotent and uniquely divisible, so with trivial
`H¹`), and the torus case for `T` (finite `n`-torsion and Hilbert 90).
