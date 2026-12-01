# Renard VI.9.1 Proposition and Theorem conclusion along an arbitrary parabolic

Module `Langlands.Representation.Exponents.RepresentedUniformCompressionStabilizationProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`.

The module contains one theorem,

`representedUniformCompressionStabilization :
  RepresentedUniformCompressionStabilizationStatement.{u, v}`,

for arbitrary independent universe levels `u` (field) and `v` (representation carrier). Its
type is exactly the Library proposition `RepresentedUniformCompressionStabilizationStatement`
of module `Langlands.Representation.Exponents.RepresentedCanonicalSectionStatements`; the
statement and its comparison with the source are explained in
`RepresentedCanonicalSectionStatements.md`.

The source is David Renard, *Représentations des groupes réductifs p-adiques*, French edition
dated 9 July 2026, VI.9.1 Proposition and the conclusion of the proof of the VI.9.1 Theorem
(printed pp.195–197, PDF pp.201–203). The registered source is
`renard-2026-representations-groupes-reductifs-padiques`, with SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## What is proved

Let `k` be a nonarchimedean local field in `Type u` and `G` a connected reductive group
scheme over `k`, with `G(k)` carrying its canonical topology and the stated locally compact
and nonarchimedean group instances. Let `P = MN` and `P̄ = M N̄` be actual rational parabolics
(`p`, `m`, `n` and `pbar`, `mbar`, `nbar`) with the same Levi (`mbar ≫ pbar = m ≫ p`) and
`P(k) ∩ P̄(k) = M(k)`. Write `N(F) = pointImage (n ≫ p)`, `M(F) = pointImage (m ≫ p)` and
`N̄(F) = pointImage (nbar ≫ pbar)`. Let `K` be a compact open subgroup and `g ∈ G(k)` an
element commuting with `M(F)` and satisfying `Jacquet.IsIwahoriContraction K N(F) M(F) N̄(F) g`.
For these data the theorem gives one `b : ℕ`, chosen before the carrier and the
representation, such that for every `V : Type v` and every smooth complex representation `ρ`:

1. for every `s ≥ b` the `s`-th power of `Jacquet.compressedAction ρ hρ K hK g` has range
   `Jacquet.stableImage` and kernel `Jacquet.powerKernelSup`;
2. `Jacquet.CompactCompressionSplits ρ hρ K hK g` holds;
3. the kernel of `Jacquet.fixedJacquetMap ρ N(F) M(F) hMN K` is `Jacquet.powerKernelSup`;
4. `Jacquet.stableImageJacquetMap ρ hρ K hK g N(F) M(F) hMN` is bijective.

## The implemented proof

The proof transports the dynamic uniform stabilization
`Langlands.Aubert.General.RationalPointFamily.uniformCompressionStabilization`
(module `Langlands.Representation.Exponents.UniformCompressionStabilization`, which proves
`UniformCompressionStabilizationStatement.{u, v}`) to the given parabolics.

1. *Dynamic realization.* `DynamicLeviConjugacy.exists_cocharacter_parabolic_levi`, applied
   with the Library theorems `parabolicDynamic` and `dynamicGeometricUnipotentRadical`, gives
   a cocharacter `χ` with `SubgroupFunctor.range p = Dynamic.parabolic χ` and
   `SubgroupFunctor.range (m ≫ p) = Dynamic.centralizer χ`.
2. *The three subgroups of points.* `pointImage_radical_eq_dynamic` gives
   `N(F) = (Dynamic.unipotent χ)(k)`. `pointImage_eq_range_carrier` and step 1 give
   `M(F) = (Dynamic.centralizer χ)(k)`. `pointImage_opposite_radical_eq_dynamic`, with the
   Library theorem `oppositeDynamicParabolicUniqueness`, the equality `mbar ≫ pbar = m ≫ p`
   and `P(k) ∩ P̄(k) = M(k)`, gives `N̄(F) = (Dynamic.unipotent χ⁻¹)(k)`, the radical of the
   inverse cocharacter.
3. *Clauses 1 and 2.* The centrality of `g` is rewritten along the Levi identification, and
   the whole contraction hypothesis along the three identifications of step 2. Then
   `uniformCompressionStabilization.{u, v}` applied to `k`, `G`, `χ`, `K` and `g` gives the
   exponent `b` before any carrier is chosen. The compressed action, its power ranges and
   kernels, the stable image and the kernel supremum depend only on `ρ`, `K` and `g`, not on
   the parabolic, so the dynamic conclusions are the first two clauses verbatim.
4. *Clause 3.* `Jacquet.powerKernelSup_eq_ker_of_iwahoriContraction`, applied to the original
   contraction hypothesis and `hMN = pointImage_le_normalizer p m n hn`, identifies
   `powerKernelSup` with the kernel of `Jacquet.fixedJacquetMap`.
5. *Clause 4.* `Jacquet.stableImageJacquetMap_bijective_of_splits`, applied to the splitting
   of clause 2 and the original contraction hypothesis, gives bijectivity of the Jacquet map
   restricted to the stable image, with values in the `K ∩ M(F)`-fixed vectors of the
   `N(F)`-coinvariants.

In Renard's proof of the VI.9.1 Theorem, clause 3 and clause 4 are the consequences of the
Proposition drawn from the two localization lemmas (PDF pp.202–203); in the Library these are
the two Iwahori contraction lemmas used in steps 4 and 5.
