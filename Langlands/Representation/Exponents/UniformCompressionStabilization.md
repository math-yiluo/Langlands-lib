# Renard VI.9.1: proof of uniform compression stabilization

Module `Langlands.Representation.Exponents.UniformCompressionStabilization`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The module contains one theorem,

`uniformCompressionStabilization : UniformCompressionStabilizationStatement.{u, v}`,

for arbitrary independent universe levels `u` (field) and `v` (representation
carrier). Its type is exactly the Library proposition
`UniformCompressionStabilizationStatement` of module
`Langlands.Representation.Exponents.UniformCompressionStabilizationStatement`,
which formulates the Proposition of Renard 2026, VI.9.1 (printed p.197 / PDF p.203)
for the dynamic parabolic of a cocharacter. The statement and its comparison with
the source are explained in `UniformCompressionStabilizationStatement.md`.

## What is proved

Let `k` be a nonarchimedean local field in `Type u`, `G` a connected reductive
group scheme over `k`, with `G(k)` carrying its canonical topology and the stated
locally compact and nonarchimedean group instances. Let `χ` be a cocharacter of
`G`, with dynamic radical `N`, centralizer `M` and opposite dynamic radical `N̄`
(the radical of the inverse cocharacter). Let `K` be a compact open subgroup and
`g ∈ G(k)` an element that commutes with every point of `M` and satisfies
`Jacquet.IsIwahoriContraction K N M N̄ g`. For these fixed data the theorem gives
one `b : ℕ` such that for every `V : Type v`, every complex representation `ρ` of
`G(k)` on `V` and every proof that `ρ` is smooth:

1. for every `s ≥ b`, `Jacquet.stableImage ρ hρ K hK g` equals the range of the
   `s`-th power of `Jacquet.compressedAction ρ hρ K hK g`, and
   `Jacquet.powerKernelSup ρ hρ K hK g` equals its kernel;
2. `Jacquet.CompactCompressionSplits ρ hρ K hK g`: the kernel supremum and the
   stable image are complementary in `V^K`.

The exponent is chosen before the carrier and the representation. No
admissibility, finite length, finite generation or finite-dimensionality is
assumed of `ρ`. As the statement allows, `b` may depend on `k`, `G`, `χ`, `K`
and `g`. The bound `b ≤ c(G, K)`, the localization clause and Remarks 1–3 of
VI.9.1 are not part of the statement and are not proved here.

## The implemented proof

The proof is one application of the Library theorem
`uniformCompressionStabilization_of_representationStatements` (module
`Langlands.Representation.Exponents.UniformCompressionRepresentationReduction`).
That theorem derives `UniformCompressionStabilizationStatement.{u, v}` from five
representation-theoretic propositions, each at universes `{u, max u v}`. The
proof supplies these five propositions by the following Library theorems, each
proved at arbitrary independent universes and here instantiated at `{u, max u v}`:

| Premise | Library theorem | Module | Source |
| --- | --- | --- | --- |
| `RationalPointsIrreducibleAdmissibleStatement` | `CuspidalSupport.rationalPointsIrreducibleAdmissible` | `CuspidalSupport.UniformAdmissibilityProof` | Jacquet's theorem, Renard VI.2.2 |
| `RationalCuspidalInertiaProductDecompositionStatement` | `CuspidalSupport.rationalCuspidalInertiaProductDecomposition` | `CuspidalSupport.RationalCuspidalInertiaProductDecompositionProof` | Renard VI.3.5 |
| `RationalCuspidalInertiaFinitenessStatement` | `CuspidalSupport.rationalCuspidalInertiaFiniteness` | `CuspidalSupport.RationalCuspidalInertiaFinitenessProof` | Renard VI.3.4, concluding remark |
| `RationalUniversalSmallProgeneratorStatement` | `CuspidalSupport.rationalUniversalSmallProgenerator` | `CuspidalSupport.RationalUniversalSmallProgeneratorProof` | Renard VI.4.1 and the following Remark |
| `RationalCuspidalInducedEmbeddingStatement` | `RationalPointFamily.rationalCuspidalInducedEmbedding` | `CuspidalSupport.RationalCuspidalInducedEmbeddingProof` | Renard VI.7.2 |

(Module names are abbreviated by omitting the prefix `Langlands.Representation.`.)
Inspecting the theorem reports only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The route through the Library reductions

The theorem itself is the composition above. The mathematics is carried by the
published reductions it invokes, which are explained in their own Markdown files.
In summary:

1. `uniformCompressionStabilization_of_representationStatements` discharges eight
   structural inputs of `uniformCompressionStabilization_of_nativeStatements`
   (module `UniformCompressionNativeAssembly`) by published theorems: the generic
   minimal parabolic, every parabolic being dynamic, conjugacy of maximal split
   tori, standard cocharacters and Levi intersections, the relative root system,
   compactness of dynamic parabolic quotients, and finiteness of the Jacquet
   fixed modules of the universal induced supercuspidal family (VI.9.2). The five
   premises above are the remaining inputs.
2. The native assembly first uses `uniformCompressionStabilizationStatement_iff_pointwise`
   (module `UniformCompressionReduction`). It replaces the uniform conclusion by
   eventual stability of the compressed action (some positive power is stable,
   Appendix C.II) on every smooth object. The implication used, from eventual
   stability on each object to the uniform conclusion, is the countable
   direct-sum diagonal argument of `Jacquet.uniformCompressionStationary_of_pointwise`:
   if no threshold `b` worked, a sum of counterexamples, one for each `b`,
   would have no stable power, because a stable power of the sum is
   stable on each summand. This is where one exponent is chosen before all
   representations; C.II turns a positive stable power into the stationary
   kernel and range chains and their complementarity.
3. For eventual stability on an arbitrary smooth object, the assembly chooses a
   maximal split torus and a generic cocharacter `ν` of `G`, independent of `χ`,
   and works with the standard parabolics of `ν`.
   `pointwiseCompressionEventuallyStable_of_cuspidalInduced` (module
   `CuspidalCompressionReduction`) applies the finite induced-cuspidal embedding
   (VI.7.2) twice. The object embeds into a finite sum `B` of normalized
   inductions of cuspidal representations from the standard Levis, and the
   quotient by its image embeds into a second such sum `C`. Compression is left
   exact on the fixed vectors, so stability on `B` and `C` gives stability on the
   object.
4. Stability on the normalized induction of a cuspidal representation of a
   standard Levi is `literalLeviInduction_eventuallyStable_of_nativeJacquet`
   (module `StandardCuspidalInductionCompression`). The cuspidal object is
   decomposed into inertia blocks of the Levi (VI.3.5). Only finitely many
   blocks have nonzero fixed vectors at a given level (VI.3.4). Each block is
   generated by the compact induction of an irreducible cuspidal representative
   from the norm kernel (VI.4.1).
   `rationalCuspidalInduction_eventuallyStable_of_nativeJacquet` reduces the
   claim to the induced generators. For a generator,
   `rationalNormKernelInducedCompressedAction_eventuallyStable` (module
   `Plancherel.RationalInducedGeneratorCompression`) uses the admissibility of the
   representative (Jacquet's theorem) and the native finiteness of the universal
   induced family over its Noetherian coefficient algebra (VI.8–VI.9.2).

## Use of the dynamic-parabolic and M-central contraction hypotheses

The cocharacter `χ` of the statement is never replaced by a standard one. The
inducing parabolics in steps 3–4 come from the separately chosen generic
cocharacter `ν`. The dynamic data of `χ` enter only through the compressed action
and its Jacquet module: `N`, `M` and `N̄` are the dynamic radical, centralizer and
opposite radical of `χ`. The criterion also uses that `M` normalizes `N` and that
`N` and `M` are closed; these come from the published dynamic semidirect
decomposition `Aubert.General.dynamic_isSemidirectDecomposition` and the
closedness of the dynamic point subgroups. The two hypotheses on `g` pass
unchanged through the uniform–pointwise equivalence, the native assembly,
`literalLeviInduction_eventuallyStable_of_nativeJacquet`,
`standardCuspidalInduction_eventuallyStable_of_nativeJacquet` and
`rationalCuspidalInduction_eventuallyStable_of_nativeJacquet`. They are used in
the native coefficient criterion that gives stability on each induced generator
(modules `Jacquet.CompressionLocalization`,
`Jacquet.CompressionCoefficientLocalization` and
`Jacquet.CoefficientScalarRestriction`). This is the localization argument of
Renard VI.9.1 (PDF pp.202–203), used in VI.9.2:

- The Iwahori factorization `K = (K ∩ N̄)(K ∩ M)(K ∩ N)`, the invariance of
  `K ∩ N` under conjugation by `g`, the exhaustion of `N` by the conjugates of
  `K ∩ N` under powers of `g`, and the contraction of `K ∩ N̄` by powers of `g⁻¹`
  make the kernel of the fixed-vector Jacquet map
  `V^K → (V_N)^{K ∩ M}` locally killed by powers of the compressed action. They
  also give every Jacquet fixed vector a translate by a power of `g` in the image
  of `V^K`.
- Centrality of `g` in `M` makes the action of `g` on the Jacquet module an
  invertible endomorphism of `(V_N)^{K ∩ M}`, and the fixed-vector Jacquet map
  intertwines the compressed action with it.

Together these identify the localization of `V^K` at the compressed action with
`(V_N)^{K ∩ M}` (`Jacquet.compressionJacquetLocalizationEquiv`), compatibly with
the coefficient algebra of the induced family. When both fixed-vector modules are
finite over that Noetherian algebra, the localization is finitely generated, and
the final proposition of Appendix C.II (printed p.279 / PDF p.285) gives a
positive stable power of the compressed action. For the induced generators,
the native finiteness inputs of step 4 provide exactly these two finiteness
conditions, for the Jacquet module of
the dynamic parabolic of `χ` and the subgroup `K ∩ M`.

## Provenance

This theorem composes published Library theorems and adds no new mathematical
claim. The source is David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.9.1
Proposition (printed pp.195–197 / PDF pp.201–203), its proof in VI.9.2–VI.9.3
(printed pp.198–200 / PDF pp.204–206) and Appendix C.II (printed pp.276–279 /
PDF pp.282–285). The Library's proof differs from the source's in two respects.
It obtains the uniform exponent by the countable direct-sum argument rather than
from the uniform admissibility bound. It treats an arbitrary element `g` central
in the dynamic Levi with the Iwahori contraction properties, rather than a
strictly dominant element of the split component.
