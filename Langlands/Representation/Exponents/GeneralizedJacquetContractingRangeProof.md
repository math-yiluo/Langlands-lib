# Renard VI.9.1, Remark 3: proof

Module `Langlands.Representation.Exponents.GeneralizedJacquetContractingRangeProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`.

The module contains one theorem,

`generalizedJacquetContractingRange : GeneralizedJacquetContractingRangeStatement.{u, v}`,

for arbitrary independent universe levels `u` (field and group schemes) and `v`
(representation carriers). Its type is exactly the Library proposition
`GeneralizedJacquetContractingRangeStatement` of module
`Langlands.Representation.Exponents.GeneralizedJacquetRemarksStatements`. That module and
its Markdown give the statement and compare it with the source.

Source: David Renard, *Représentations des groupes réductifs p-adiques*, French edition
dated 9 July 2026, VI.9.1, Remarque 3 and the paragraph of its proof beginning "Le
troisième point résulte assez facilement du deuxième" (printed p.198 / PDF p.204). That
paragraph uses Théorème V.5.2 (iii) (printed p.123 / PDF p.129). Registered source
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## What is proved

Let `k` be a nonarchimedean local field and `G` a connected reductive group over `k`, with
`G(k)` carrying its canonical topology and the stated locally compact and nonarchimedean
group instances. Let `P = MN` and `P̄ = MN̄` be rational parabolic subgroups with the same
rational Levi subgroup `M`, geometric unipotent radicals `N` and `N̄`, and
`P(k) ∩ P̄(k) = M(k)`. Let `K` be a compact open subgroup and `t₀` an element commuting with
every point of `M(k)` and satisfying
`Jacquet.IsIwahoriContraction K N(k) M(k) N̄(k) t₀`. Let `a : A → M` be a split component
with a root presentation of `P`, and `Δ` the restricted simple roots of `P` on `A`.

Then there is `ε > 0` such that for every `t ∈ A(k)` with `|α(t)| < ε` for all `α ∈ Δ`, and
every smooth complex representation `ρ` on `V`, the compressed action `v ↦ e_K(ρ(t) v)`
on `V^K` has kernel `V^K_0` and range `V^K_*`. Here `V^K_0` is the supremum of the kernels
and `V^K_*` the intersection of the ranges of the powers of the compressed action of `t₀`.
The number `ε` does not depend on the representation. No admissibility, finite length or
finite generation is assumed of `ρ`.

## The implemented proof

The theorem is one application:

```lean
generalizedJacquetContractingRange_of_stabilization
  RationalPointFamily.uniformCompressionStabilization.{u, v}
```

* `RationalPointFamily.uniformCompressionStabilization :
  RationalPointFamily.UniformCompressionStabilizationStatement.{u, v}` (module
  `Langlands.Representation.Exponents.UniformCompressionStabilization`) is the Proposition
  of VI.9.1 for the dynamic parabolic of a cocharacter. For a compact open `K` and an
  `M`-central Iwahori contraction `g`, it gives one exponent `b`, chosen before the
  representation. From `b` on, the power kernels and power ranges of the compressed action of
  `g` on `V^K` are `V^K_0` and `V^K_*`, and these two submodules are complementary.
* `generalizedJacquetContractingRange_of_stabilization` (module
  `Langlands.Representation.Exponents.GeneralizedJacquetContractingRangeOfStabilization`)
  derives `GeneralizedJacquetContractingRangeStatement.{u, v}` from that Proposition, at the
  same universes. It applies the reduction
  `generalizedJacquetContractingRange_of_uniformStabilization` (module
  `Langlands.Representation.Exponents.GeneralizedJacquetContractingRangeReduction`) to the
  Proposition and to the two-sided contraction theorem `splitComponentOppositeContraction`
  (Renard V.5.2 (iii) on all of `A^+(ε)`, module
  `Langlands.Representation.Exponents.SplitComponentOppositeContractionProof`).

The reduction works as follows; its Markdown gives the details.

1. **Dynamic description.** A cocharacter `χ` is chosen with `P` its dynamic parabolic
   and `M` its centralizer. Then `N(k)`, `M(k)` and `N̄(k)` are the dynamic radical, the
   centralizer and the opposite dynamic radical. Rewriting along these equalities transports
   the Proposition to every `M(k)`-central Iwahori contraction for `(N(k), M(k), N̄(k))`.
2. **Exponent.** Applied to `t₀`, the Proposition gives `b ≥ 1` with
   `V^K_* = Im A_{t₀}^b` and `V^K_0 = ker A_{t₀}^b` for every smooth representation.
3. **Compact sets.** `C = t₀^{-b} (K ∩ N(k)) t₀^b` and `C̄ = t₀^b (K ∩ N̄(k)) t₀^{-b}` are
   compact subsets of `N(k)` and `N̄(k)`, because `N(k)` and `N̄(k)` are closed and
   normalized by `M(k)`.
4. **Contraction.** The two-sided contraction theorem, applied to `C`, `C̄` and the
   neighbourhood `K` of `1`, gives `ε`. For `t ∈ A^+(ε)` and `g` its image in `G(k)`,
   conjugation by `g` maps `C` into `K` and conjugation by `g⁻¹` maps `C̄` into `K`
   (Renard's inclusions `C ⊂ t^{-1} K_N t` and `C̄ ⊂ t K_{N̄} t^{-1}`). So `g` dominates
   `t₀^b` in the sense of the module
   `Langlands.Representation.Jacquet.DominatedIwahoriContraction`.
5. **Centrality.** `g` lies in `M(k)` and commutes with `M(k)`, because the split component
   is central in `M`.
6. **Conclusion.** By `Jacquet.IsIwahoriContraction.of_dominates`, `g` is an
   `M(k)`-central Iwahori contraction, so by step 1 its compression splits.
   `Jacquet.ker_range_compressedAction_of_dominates` then gives `ker A_g = V^K_0` and
   `Im A_g = V^K_*`. It uses the factorizations `A_g = A_Y ∘ A_{t₀}^b = A_{t₀}^b ∘ A_Y` with
   `Y = t₀^{-b} g` and the identification of kernel suprema with the kernel of the
   Jacquet map.

This route differs from Renard's, who compares `A_t` with the averages of Remark 2. The
`M`-centrality and Iwahori contraction hypotheses on `t₀` are used in four places. They
feed the Proposition in step 2. They place `t₀` in `M(k)`, so that it normalizes `N(k)`
and `N̄(k)` in step 3. In step 6 they make `g` an Iwahori contraction
(`Jacquet.IsIwahoriContraction.of_dominates`). They also give the factorizations in
`Jacquet.ker_range_compressedAction_of_dominates`.
