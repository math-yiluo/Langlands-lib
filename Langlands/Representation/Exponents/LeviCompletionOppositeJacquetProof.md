# Renard VI.9.7: proof of the completion isomorphism

Module `Langlands.Representation.Exponents.LeviCompletionOppositeJacquetProof`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

The module contains one theorem,

```text
leviCompletionOppositeJacquet : LeviCompletionOppositeJacquetStatement.{u, v}
```

for arbitrary independent universe levels `u` (field) and `v` (representation carrier).
Its type is exactly the Library proposition `LeviCompletionOppositeJacquetStatement` of
module `Langlands.Representation.Exponents.LeviCompletionOppositeJacquetStatement`, which
formulates the Theorem of Renard 2026, VI.9.7 (printed p.205 / PDF p.211), for
represented parabolics. The statement, its notation and its comparison with the source
are explained in `LeviCompletionOppositeJacquetStatement.md`. Inspecting the theorem
reports only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

Let `k` be a nonarchimedean local field in `Type u` and `G` a connected reductive group
scheme over `k`, with `G(F)` carrying its canonical topology and the stated local
compactness and nonarchimedean-group instances. Let `P = MN` and `P̄ = M N̄` be two actual
rational parabolic triples with `mbar ≫ pbar = m ≫ p` and `P(F) ∩ P̄(F) = M(F)`. The
theorem gives a family of `ℂ`-linear isomorphisms, one for every smooth complex
representation `π` of `G(F)` with carrier in `Type v`,

`φ_π : completionFixed π NG ≃ completion (r_{P̄}^G π)`,

that is `V̄^N ≃ \overline{r_{P̄}^G(V)}`, such that

- (characterization) for every compact open `K` of `G(F)` and every `g` commuting with
  `M(F)` with `Jacquet.IsIwahoriContraction K N̄(F) M(F) N(F) g`, and every compact open
  `K_M` of `M(F)` whose image under `incM` is `K ∩ M(F)`, the `K_M`-component of
  `φ_π(x)` is `j_{N̄}(x_K)`;
- (naturality) for every morphism `f : π → σ`, if the components of `y ∈ W̄^N` are the
  images under `f` of those of `x ∈ V̄^N`, then every component of `φ_σ(y)` is the image
  under `r_{P̄}^G(f)` of the corresponding component of `φ_π(x)`.

No hypothesis is added to the statement; in particular `π` is an arbitrary smooth
representation, with no admissibility or finiteness assumption.

## The implemented proof

The proof is one application of the Library theorem
`leviCompletionOppositeJacquet_of_structure` (module
`Langlands.Representation.Exponents.LeviCompletionStructure`). That theorem derives
`LeviCompletionOppositeJacquetStatement.{u, v}` from two propositions, which the proof
supplies by proved Library theorems:

| Premise | Library theorem | Module | Source |
| --- | --- | --- | --- |
| `GroupScheme.ParabolicDynamicStatement.{u}` | `GroupScheme.parabolicDynamic` | `Langlands.GroupScheme.Absolute.ParabolicDynamicProof` | parabolic subgroups are dynamic, Milne, Theorem 25.1 |
| `RationalPointFamily.UniformCompressionStabilizationStatement.{u, v}` | `RationalPointFamily.uniformCompressionStabilization` | `Langlands.Representation.Exponents.UniformCompressionStabilization` | Renard VI.9.1, Proposition |

The stabilization theorem is used at the same universes `{u, v}` as the target.

## The route through the reduction

The mathematics is carried by `leviCompletionOppositeJacquet_of_structure`, explained in
`LeviCompletionStructure.md`, and by the comparison `leviCompletionComparisonEquiv`,
explained in `LeviCompletionComparison.md`. In summary:

1. Parabolic dynamics realizes `P̄` and its Levi as the dynamic parabolic and centralizer
   of a cocharacter `χ`. Then `N̄(F)` is the dynamic radical `N(χ)(F)`, and the proved
   opposite-parabolic uniqueness `GroupScheme.oppositeDynamicParabolicUniqueness`, with
   the same-Levi and intersection hypotheses, identifies `N(F)` with `N(χ⁻¹)(F)`.
2. The dynamic contraction results give one `M(F)`-central element and a
   neighbourhood-cofinal basis of compact open subgroups `K` with opposite Iwahori
   contractions for these subgroups, chosen before any representation.
3. At each basis subgroup `K`, uniform stabilization supplies an exponent `b`, chosen
   before the representation and valid for every smooth `π`. Let
   `A = Jacquet.compressedAction`, the operator `v ↦ e_K π(g) v` on `V^K`. For every
   `s ≥ b`, the stable image `V^K_* = Jacquet.stableImage` (the intersection of the
   ranges of all powers of `A`) equals `im(A^s)`. The stabilized kernel
   `Jacquet.powerKernelSup` (the supremum of the kernels of all powers of `A`) equals
   `ker(A^s)`. The two are complementary in `V^K` (`Jacquet.CompactCompressionSplits`).
   This complement is the stabilized kernel `ker(A^b)`, as in the Proposition of VI.9.1,
   and not in general the kernel of `A` itself. From this splitting,
   `Jacquet.stableImageJacquetMap_bijective_of_splits` makes the Jacquet map
   `V^K_* → (V_{N̄})^{K_M}` bijective. This is VI.9.1 with the roles of `P` and `P̄`
   exchanged, as in the source proof of VI.9.7.
4. `leviCompletionComparisonEquiv` assembles these levelwise bijections into the linear
   equivalence `φ_π` from the `N(F)`-fixed part of the completion of `V` to the
   completion of the normalized opposite Jacquet module. The normalizing character is
   trivial on compact subgroups, so the normalized and unnormalized Jacquet modules have
   the same averaging idempotents.
5. The characterization uses only the factorization field of the test
   `IsIwahoriContraction`; the test subgroup need not belong to the basis of step 2 or
   have the same contracting element. Naturality follows from the componentwise
   naturality of the comparison for the maps induced by `f`.

## Provenance

The theorem composes proved Library theorems and adds no new mathematical claim. The
source is David Renard, *Représentations des groupes réductifs p-adiques*, French edition
dated 9 July 2026, registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.9.7,
Theorem and its proof (printed pp.205–206 / PDF pp.211–212), and VI.9.1 (printed
pp.195–198 / PDF pp.201–204). The Library route follows the source's stable-image
description of the completion, `\overline{V_{N̄}} = lim_K V_{N̄}^{K_M} ≃ lim_K V^K_*`, with
the subgroups `K` taken from a contraction basis of the dynamic parabolic.
