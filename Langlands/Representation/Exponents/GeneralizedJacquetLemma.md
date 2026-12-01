# Renard VI.9.1: proof of the generalized Jacquet lemma for dynamic parabolics

Module `Langlands.Representation.Exponents.GeneralizedJacquetLemma`, namespace
`Langlands.Aubert.General.RationalPointFamily`.

The module contains one theorem,

`generalizedJacquetLemma : GeneralizedJacquetLemmaStatement.{u, v}`,

for arbitrary independent universe levels `u` (field) and `v` (representation
carrier). Its type is exactly the Library proposition `GeneralizedJacquetLemmaStatement`
of module `Langlands.Representation.Exponents.UniformCompressionStabilizationStatement`,
which formulates the Theorem of Renard 2026, VI.9.1 (printed pp.195–197 / PDF
pp.201–203) for the dynamic parabolic of a cocharacter. The statement and its comparison
with the source are explained in `UniformCompressionStabilizationStatement.md`.

## What is proved

Let `k` be a nonarchimedean local field in `Type u` and `G` a connected reductive group
scheme over `k`, with `G(k)` carrying its canonical topology and the stated locally
compact and nonarchimedean group instances. Let `χ` be a cocharacter of `G`, with
dynamic radical `N`, centralizer `M` and opposite dynamic radical `N̄` (the radical of
the inverse cocharacter). Let `K` be a compact open subgroup and `g ∈ G(k)` an element
that commutes with every point of `M` and satisfies
`Jacquet.IsIwahoriContraction K N M N̄ g`. Then for every `V : Type v` with
`[AddCommGroup V] [Module ℂ V]`, every complex representation `ρ` of `G(k)` on `V` and
every proof that `ρ` is smooth, the map

`Jacquet.fixedJacquetMap ρ N M (Dynamic.centralizer_le_normalizer_unipotent χ (Over.mk (𝟙 _))) K.toSubgroup`

is surjective: every vector of the Jacquet module `V_N` fixed by `K ∩ M` is the image,
under the coinvariant quotient, of a `K`-fixed vector of `V`.

No admissibility, finite length, finite generation or finite-dimensionality of fixed
vectors is assumed of `ρ`, and no stabilization statement is a premise of the theorem.
Inspecting the theorem reports only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The implemented proof

The proof is one application:

`generalizedJacquetLemma_of_uniformCompressionStabilization uniformCompressionStabilization.{u, v}`.

- `uniformCompressionStabilization : UniformCompressionStabilizationStatement.{u, v}`
  (module `Langlands.Representation.Exponents.UniformCompressionStabilization`) is the
  Library proof of the Proposition of Renard VI.9.1 for dynamic parabolics. For the
  fixed data `k`, `G`, `χ`, `K`, `g` and the two hypotheses on `g`, it provides one
  exponent `b` such that for every smooth representation on a carrier in `Type v`, every
  power range of the compressed action `C = Jacquet.compressedAction ρ hρ K hK g` (the
  endomorphism `v ↦ e_K(ρ(g)v)` of `V^K`) of exponent at least `b` equals the stable
  image, every such power kernel equals the kernel supremum, and these two submodules
  split `V^K`. Its proof and the route through the Library's reductions are explained
  in `UniformCompressionStabilization.md`.
- `generalizedJacquetLemma_of_uniformCompressionStabilization` (module
  `Langlands.Representation.Exponents.GeneralizedJacquetReduction`) derives
  `GeneralizedJacquetLemmaStatement.{u, v}` from `UniformCompressionStabilizationStatement.{u, v}`.

The deduction proceeds as follows. It introduces the field, the group scheme, the
canonical topology on rational points, the cocharacter, `K`, `g` and its two hypotheses,
and then `V`, `ρ` and the smoothness proof. It applies the stabilization proof to exactly
these data and obtains `b`. From the first conclusion it keeps only the range
equalities: for every `s ≥ b`, `range (C ^ s) = stableImage = range (C ^ b)`, so the power
ranges of `C` are stationary from `b` on. It then applies
`Jacquet.fixedJacquetMap_surjective_of_stationaryRanges` (module
`Langlands.Representation.Jacquet.StationaryRangeLift`) with the contraction hypothesis
and the normalizer proof `Dynamic.centralizer_le_normalizer_unipotent χ (Over.mk (𝟙 _))`
that appears in the target.

That helper theorem works for an arbitrary smooth representation of a topological group
and has no finiteness hypothesis. Write `j` for the coinvariant quotient restricted to
`K`-fixed vectors and `B` for the action of `g`, viewed as an element of `M`, on the
coinvariants `V_N`.

1. **Intertwining.** `j(C^r x) = B^r j(x)` for every `K`-fixed `x` and every `r`
   (`mk_compressedAction_pow_of_iwahoriContraction`, by induction from the one-step
   identity `mk_compressedAction_of_iwahoriContraction` of module
   `Langlands.Representation.Jacquet.IwahoriContractionAdmissibility`).
2. **A translate lifts.** For every `K ∩ M`-fixed `y ∈ V_N` there are `s` and a
   `K`-fixed `x` with `j(x) = B^s y`
   (`exists_pow_fixedJacquetMap_preimage_of_iwahoriContraction`). Choose a lift `v` of
   `y`. By smoothness and the contraction of `K ∩ N̄` under powers of `g⁻¹`, some
   `ρ(g^s)v` is fixed by `K ∩ N̄`. The quotient of each `K`-translate of `ρ(g^s)v` is
   `B^s y`, by the Iwahori factorization of `K`, the stability of `K ∩ M` under
   conjugation by `g⁻¹`, the `K ∩ M`-fixedness of `y` and the triviality of the action of
   `N` on `V_N`. Normalized averaging over `K` gives the `K`-fixed vector `x`.
3. **Cancellation.** Range stationarity gives `w ∈ V^K` with `C^(b+s) w = C^b x`. By step 1,
   `B^(b+s) j(w) = B^b j(x) = B^(b+s) y`, and `B^(b+s)` is invertible because it is the
   action of a group element. Hence `j(w) = y`.

Neither the kernel stationarity nor the splitting in the stabilization conclusion is
needed for surjectivity. The deduction avoids the localization of `V^K` used by Renard.

## Use of the dynamic-parabolic and M-central contraction hypotheses

- **Dynamic parabolic.** `N`, `M` and `N̄` are the rational points of the dynamic radical
  of `χ`, of its centralizer and of the dynamic radical of the inverse cocharacter. They
  are passed unchanged to both the stabilization theorem and the helper. The helper uses
  that `M` normalizes `N` only through the published proof
  `Dynamic.centralizer_le_normalizer_unipotent χ (Over.mk (𝟙 _))`, which defines the
  action of `M` on `V_N` and its `K ∩ M`-fixed vectors in the target. The stabilization
  theorem uses the full geometric setting: the connected reductive group over the local
  field and the dynamic parabolic of `χ`.
- **Contraction hypothesis.** `Jacquet.IsIwahoriContraction K N M N̄ g` is used twice.
  The stabilization theorem uses it to produce the exponent `b`. The helper uses its
  fields directly: `g ∈ M`, the factorization `K = (K ∩ N̄)(K ∩ M)(K ∩ N)`, the stability
  of `K ∩ M` and `K ∩ N̄` under conjugation by `g⁻¹`, and the contraction of `K ∩ N̄`
  into every open subgroup under powers of `g⁻¹`. These give the intertwining of step 1
  and the lifting of step 2.
- **Centrality in `M`.** The hypothesis that `g` commutes with every point of `M` is a
  premise of the stabilization theorem and is passed to it unchanged. Behind that
  theorem, centrality makes the action of `g` on `V_N` preserve the `K ∩ M`-fixed vectors,
  giving the linear automorphism `Jacquet.fixedJacquetCentralEquiv` of `(V_N)^{K ∩ M}`
  (module `Langlands.Representation.Jacquet.CompressionLocalization`). This automorphism
  enters the identification of the localization of `V^K` at the compressed action with
  `(V_N)^{K ∩ M}` over a Noetherian coefficient algebra, and through it the stability
  criterion `Jacquet.CoefficientRestriction.compressedAction_eventuallyStable_of_native_finite`
  (module `Langlands.Representation.Jacquet.CoefficientScalarRestriction`), which
  takes centrality as a premise. The
  surjectivity helper itself does not use centrality: its cancellation takes place in
  `V_N`, where the action of `g` is invertible because it is a group action.

## Scope

The theorem retains the full conclusion of the statement for all smooth complex
representations on carriers in `Type v`. As in the statement, the subgroup `K` is
required to admit an `M`-central element `g` with the Iwahori contraction properties,
which is stronger than the source's hypothesis of an Iwahori decomposition alone. The
localization clause, the bound `b ≤ c(G, K)` and Remarks 1–3 of VI.9.1 are not part of
the statement and are not proved here.

## Provenance

This theorem composes published Library theorems and adds no new mathematical claim.
The source is David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: the Theorem of
VI.9.1 (printed pp.195–197 / PDF pp.201–203) and its deduction from the Proposition
(PDF pp.202–203). Renard deduces the Theorem from the Proposition, the equality of the
kernel of the quotient on `V^K` with the union of the power kernels, and a localization
lemma. The Library's deduction instead uses only stationarity of the power ranges,
together with the intertwining and lifting arguments above.
