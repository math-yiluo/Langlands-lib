# Waldspurger VIII.3.2 on the actual compatible split-central quotient

`Langlands.HarishChandraSchwartz.rationalCuspidalConjugationIntegrability`
proves `RationalCuspidalConjugationIntegrabilityStatement.{u}` (module
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalConjugationStatement`)
at an arbitrary universe `u`. The theorem has no hypotheses; its type is
exactly the statement. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.
[Target statement](RationalCuspidalConjugationStatement.md) ·
[Assembly](RationalConjugationIntegrabilityAssembly.md) ·
[VIII.3.1](RationalCuspidalConjugationBoundProof.md)

## The statement

Let `F` be a nonarchimedean local field (of either characteristic), `G` an
affine, locally finite type connected reductive group scheme over `F`,
`i : S → G` a maximal split torus, `ν` a generic cocharacter with minimal
standard parabolic `P₀ = standardParabolicPoints i ν ∅`, and `K0` any subgroup
of `G(F)` with `SimultaneousStandardBasisAt i ν K0`. Let `K` be any compact open
subgroup with `G(F) = P₀(F) K`, and `ρ` any closed matrix representation on a
nonempty finite index. Let `s : T → G` be a split component
(`IsSplitComponent s`), `A_G(F)` the image `(rationalPoints.map s).range` of its
rational points, and give `A_G(F)` and the left quotient
`LeftQuotient A_G(F) = A_G(F)\G(F)` any Borel measurable structures. Let `muG`
be any Haar measure on `G(F)`, `muA` any right-invariant Haar measure on
`A_G(F)`, and `muQ` any measure on the quotient with
`IsCompatible A_G(F) muG muA muQ`. Then
`RationalCuspidalConjugationIntegrability hKc hPK ρ s hs muG muQ` holds:

1. for every `f₁` in the intrinsic cuspidal submodule
   `rationalCuspidalSubmodule hKc hPK ρ`, every `f₂` in
   `RationalSchwartzSpace hKc hPK ρ` and every `h ∈ G(F)`, the function
   `g ↦ f₁(h g h⁻¹) f₂(g)` is `Integrable` for `muG`;
2. for every such `f₁` and `f₂`, the function
   `rationalLeftConjugationPairing hKc hPK ρ s hs muG f₁ f₂`, which sends the
   class of `h` to `∫ f₁(h g h⁻¹) f₂(g) dmuG(g)`, is Bochner `Integrable` for
   `muQ` on `A_G(F)\G(F)`: it is a.e. strongly measurable and the integral of
   its norm is finite.

The cases of relative rank zero, nonsplit and non-quasisplit groups and
positive characteristic are included; no rank, splitness or characteristic
condition is assumed, and no bound, cover, volume, summability, measurability
or convergence hypothesis is added.

## The proof

The Lean term is one application:

```
rationalCuspidalConjugationIntegrability_of_bound_and_jointSpecialCompactBasis
  rationalCuspidalConjugationBound
  Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
```

`rationalCuspidalConjugationIntegrability_of_bound_and_jointSpecialCompactBasis`
(module `RationalConjugationIntegrabilityAssembly`) proves
`RationalCuspidalConjugationIntegrabilityReductionStatement`, the implication

```
RationalCuspidalConjugationBoundStatement →
  JointSpecialCompactBasisExistenceStatement →
  RationalCuspidalConjugationIntegrabilityStatement
```

at the same universe. Both premises are closed propositions proved by
theorems of the Library without hypotheses:

- `RationalCuspidalConjugationBoundStatement` (Waldspurger's Proposition
  VIII.3.1 on actual rational points), by `rationalCuspidalConjugationBound`
  (module `RationalCuspidalConjugationBoundProof`): for the same choices of
  `F`, `G`, `i`, `ν`, `K0`, `K`, `ρ` and every Haar measure `muG`, every inner
  conjugation integral converges, and for every real `r` the conjugation
  integral is bounded by a constant times `δ₀(a) (1 + σ(a))^(-r)` on the full
  minimal chamber intersected with the common norm kernel `G¹`.
  [Proof](RationalCuspidalConjugationBoundProof.md)
- `JointSpecialCompactBasisExistenceStatement` (Renard V.5.1–V.5.2), by
  `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`
  (module `Langlands.BruhatTits.SpecialCompact.JointBasisProof`): one apartment
  datum and special vertex give a compact open subgroup with the special
  compact properties, the Iwasawa and Cartan decompositions for `G` and its
  standard Levis, and the simultaneous standard basis, for one represented
  torus centralizer. [Proof](../../BruhatTits/SpecialCompact/JointBasisProof.md)

## Route of the assembly

The assembly, which this theorem applies, proceeds as follows; its Markdown
gives more detail.

- It specializes the VIII.3.1 statement to the choices of the VIII.3.2 target
  (with the target's own `K0`, `K`, `ρ` and `muG`), and turns the joint
  structural statement into `RationalSplitCentralUniformizerCover i ν s` by
  `rationalSplitCentralUniformizerCover_of_jointSpecialCompactBasis` (module
  `RationalSplitCentralUniformizerCover`): the quotient `A_G(F)\G(F)` is covered
  by images of `H a Y` with a compact open `H`, a compact `Y`, and `a` a
  uniformizer power of a dominant cocharacter lying in `G¹`.
- The local theorem
  `rationalCuspidalConjugationIntegrability_of_bound_and_uniformizerCover`
  then proves the conclusion for the supplied `muG`, `muA` and compatible `muQ`.
  Unimodularity of the connected reductive group gives right invariance of
  `muG`. The cells' `muQ`-volumes are bounded by a constant times `δ₀(a)⁻¹`
  (`exists_rationalSplitCentralQuotient_measure_compact_cell_le_inverse_modulus`,
  Waldspurger I.1 (5)), and `(1 + σ(a))^(-d)` is summable over the cocharacter
  lattice for some natural `d`
  (`exists_summable_rationalHeight_uniformizerPowers`). Smoothness makes the
  conjugates of `f₁` by `H` and of `f₂` by `Y⁻¹` finite families
  (`finite_rationalConjugates`, `finite_rationalInverseConjugates`); each
  conjugate of `f₁` is again intrinsic cuspidal, so VIII.3.1 bounds each pair
  uniformly. The published a.e. strong measurability theorem
  `aestronglyMeasurable_rationalLeftConjugationPairing` and the adapter
  `integrable_rationalLeftConjugationPairing_of_conjugationIntegralBound`
  give Bochner integrability. The inner convergence for every conjugator is
  the first component of the VIII.3.1 conclusion.

The right-quotient formulation, with its explicitly transported measure,
follows from this theorem by `rationalCuspidalConjugationIntegrability_iff_right`
(module `RationalCuspidalConjugationStatement`); this module does not use it.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333,
DOI 10.1017/S1474748003000082, Corollary VIII.3.2 and its proof, printed
pp. 326–327 (PDF pp. 92–93), using Proposition VIII.3.1, printed pp. 323–326
(PDF pp. 89–92). Registered source `waldspurger-2003-plancherel`, SHA256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`. The Lean
statement uses the intrinsic cuspidal kernel of the Library
(`rationalCuspidalSubmodule`), defined by integrability and vanishing of the
constant terms along every proper standard parabolic; it does not identify
this kernel with the image of Waldspurger's recursive VIII.2 construction.
