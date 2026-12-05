# Distributions invariant under conjugation by a subgroup of units

The module `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution` defines,
for a topological ring `A` and a subgroup `Γ` of its unit group `Aˣ`, the distributions on `A`
invariant under conjugation by the elements of `Γ`, and the space of such distributions
supported in the closure of the saturation of a set under the whole unit group. For `Γ = ⊤`
these are the conjugation-invariant distributions and Harish-Chandra's space `J(ω)` of the module
`Langlands.HarmonicAnalysis.UnitConjugation.InvariantDistribution`.

## Setting

`A : Type v` with `[Ring A] [TopologicalSpace A] [IsTopologicalRing A]`, and `Γ : Subgroup Aˣ`.
The conjugation `X ↦ u X u⁻¹` by a unit `u` is `conjugationHomeomorph u`, the saturation
`⋃_{u ∈ Aˣ} u ω u⁻¹` is `conjugationSaturation ω`, and distributions are the Library's
`Distribution A` (complex linear forms on the Schwartz–Bruhat space `SchwartzBruhat A`), as in
`InvariantDistribution`.

## Definitions

- `IsSubgroupConjugationInvariant Γ D`:
  `Distribution.pushforward (conjugationHomeomorph u) D = D` for every `u ∈ Γ`. By
  `isSubgroupConjugationInvariant_iff` this says `D (f ∘ Ad u) = D f` for every `u ∈ Γ` and every
  Schwartz–Bruhat function `f`.
- `subgroupConjugationInvariant Γ`: the complex subspace of `Distribution A` of these
  distributions (`mem_subgroupConjugationInvariant_iff`).
- `subgroupInvariantSupportedIn Γ ω = subgroupConjugationInvariant Γ ⊓ Distribution.supportedOn
  (closure (conjugationSaturation ω))`: the `Γ`-invariant distributions supported in the closure
  of the saturation of `ω` under the whole unit group `Aˣ`
  (`mem_subgroupInvariantSupportedIn_iff`). The support condition is the Library's annihilator
  condition, as for `invariantSupportedIn`.

## Basic properties

- `IsSubgroupConjugationInvariant.mono`: invariance under `Γ` implies invariance under every
  subgroup `Γ' ≤ Γ`.
- `isSubgroupConjugationInvariant_top_iff`: invariance under `⊤` is `IsConjugationInvariant`.
- `IsConjugationInvariant.isSubgroupConjugationInvariant` and
  `conjugationInvariant_le_subgroupConjugationInvariant`: an `Aˣ`-invariant distribution is
  `Γ`-invariant for every `Γ`.
- `subgroupInvariantSupportedIn_mono`: the space grows when `Γ` shrinks or `ω` grows.
- `subgroupInvariantSupportedIn_top`: `subgroupInvariantSupportedIn ⊤ ω = invariantSupportedIn ω`,
  Harish-Chandra's `J(ω)`.
- `invariantSupportedIn_le_subgroupInvariantSupportedIn`: `J(ω)` is contained in
  `subgroupInvariantSupportedIn Γ ω` for every `Γ`.

## Origin and the case in view

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, source ID
`harish-chandra-1999-admissible-invariant-distributions` (PDF page = printed page + 15),
Introduction, printed pp. 1–2: for the group `G` of rational points of a connected reductive
group with Lie algebra `g`, `J` is the space of `G`-invariant distributions on `g` and `J(ω)` the
subspace of those with support in `cl(ω^G)`, `ω^G = ⋃_{x ∈ G} Ad(x)ω`.

The case in view: `A` is a finite-dimensional semisimple algebra over a nonarchimedean local
field `F` of characteristic zero and `Γ` contains the commutator subgroup `[Aˣ, Aˣ]`. Write
`A = ∏ A_i` with `A_i` central simple over a finite extension `F_i` of `F`, and let
`G' = SL₁(A) × Z(A)ˣ`, a connected reductive group over `F` (the product of the groups of
reduced norm one of the `A_i` and of the Weil restrictions of `GL₁` from the `F_i`). Its Lie
algebra is `A`, the sum of the reduced-trace-zero part and the centre, and its rational points act
on `A` by conjugation through `SL₁(A)(F)`, the centre acting trivially. Over a local field
`SL₁(A)(F) = [Aˣ, Aˣ]`: for a division algebra this is the theorem of Nakayama and Matsushima,
and for matrix algebras over it it follows with the Dieudonné determinant (Platonov and
Rapinchuk, *Algebraic Groups and Number Theory*, 1994, source ID
`platonov-rapinchuk-1994-algebraic-groups-number-theory`, §1.4.3, printed pp. 30–31, and §1.5.2,
printed pp. 39–40). So a distribution invariant under such a `Γ` is invariant under `G'(F)`.

The space `subgroupInvariantSupportedIn Γ ω` is defined for every set `ω`. When `ω` is compact,
it lies in Harish-Chandra's `J(ω')` for `G'` with `ω'` compact: the image `SL₁(A)(F) · Z(A)ˣ` of
`G'(F)` has finite index in `Aˣ` (the quotient is `∏ F_iˣ / (F_iˣ)^{d_i}` through the reduced
norm, `d_i` the degree of `A_i`, finite in characteristic zero), so the `Aˣ`-saturation of `ω`
is the `G'(F)`-saturation of the union `ω'` of finitely many conjugates of `ω`, and this finite
union of compact sets is compact. Without compactness of `ω` no such compact `ω'` need exist:
for `A = F` and `Γ = Aˣ` conjugation is trivial, an additive Haar measure is an invariant
distribution supported in `closure (conjugationSaturation A) = A`, and it is positive on the
indicator of a compact open ball disjoint from any given compact set.
