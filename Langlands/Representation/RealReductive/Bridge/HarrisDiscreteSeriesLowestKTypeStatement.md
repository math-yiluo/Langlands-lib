# The lowest compact type of a Harris discrete-series summand

Module `Langlands.Representation.RealReductive.Bridge.HarrisDiscreteSeriesLowestKTypeStatement`,
namespace `Langlands.RealReductive.Bridge`.

This file states the specialization of Borel–Wallach, Chapter II, Proposition 5.2 (the lowest
`K`-type of a discrete series) to an irreducible summand of a member of the Harris
discrete-series packet. It states the proposition and does not prove it.

## Source

A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
reductive groups*, second edition, Mathematical Surveys and Monographs 67, AMS, 2000,
Chapter II, §5.1–5.2, printed p. 40. For a connected semisimple group with finite centre and
a compact Cartan subgroup `T ⊆ K`, and a discrete series `π` with Harish-Chandra parameter
`λ`, let `Φ⁺` be the positive system of `λ`, `ρ` and `ρ_k` the half sums of its roots and of
its compact roots, and `ρ_n = ρ − ρ_k`. Proposition 5.2 says that the irreducible
representation of `K` of highest weight `λ + ρ − 2ρ_k` occurs in `π|_K` with multiplicity
one, and that every irreducible representation of `K` occurring in `π|_K` has highest weight
`λ + ρ − 2ρ_k + Q`, with `Q` a sum of elements of `Φ⁺`. Borel–Wallach attribute this to
Schmid (1975) and Wallach (1976), their references [97] and [109], and note that it also
follows from Blattner's formula, proved by Hecht and Schmid (1976), their reference [57].
Those three articles were not consulted; the statement here follows the formulation of
Borel–Wallach.

## Definitions

- `harrisRootVector i a b`: the matrix unit `E_ab` at the place `i`, an element of
  `HarrisUnitaryLieAlgebra n I = ∏_{i ∈ I} 𝔤𝔩_n(ℂ)`. Its weight for the diagonal is the root
  `e_a − e_b` at `i`.
- `harrisPositiveNoncompactRootSum d c i j`: the `j`-th coordinate at the place `i` of the sum
  of the roots `e_a − e_b` with `c i b < c i a` whose root vector `harrisRootVector i a b` is
  not in `harrisUnitaryCompactLie n I d`. The compact Lie algebra contains every matrix at a
  place other than `d` and the block-diagonal matrices (blocks of sizes `n − 1` and `1`) at
  `d`, so the sum vanishes away from `d`. For `c` injective at every place it is `2ρ_n` for
  the positive system of roots positive on `c`.
- `harrisCompactHighestWeightSpace D C P S hL c μ`: the subspace of the summand `S` of the
  vectors `x` such that every element of `harrisUnitaryCompactLie` supported on the entries
  `(i, a, b)` with `c i b < c i a` acts on `x` by zero, and every diagonal element `X` acts
  by the scalar `∑ i, ∑ a, μ i a * X i a a`. The Lie algebra acts through the pair inclusion
  `harrisPacketUnitaryPairInclusion D C` and `restrictLieAction P.lie S hL`. The elements of
  the compact Lie algebra supported on those entries span the root spaces of the compact roots
  positive on `c`, so for `c` injective at every place this is the space of highest weight
  vectors of weight `μ` for the compact group, and its dimension is the multiplicity in `S` of
  the compact type of highest weight `μ`.
- `HarrisDiscreteSeriesLowestKTypeStatement`: the hypotheses are those of
  `Langlands.Shimura.KottwitzReal.HarrisPacketSummandCohomologyStatement` (module
  `Langlands.Shimura.PEL.HarrisPacketCohomologyReduction`): an irreducible coefficient `ξ`
  (`IsIrreducibleCoefficient`), a central character, a Haar measure on the norm-one section,
  a packet member `P` (`IsPacketMember`), and a subspace `S` of its `K∞`-finite vectors,
  stable under `K∞` and `𝔤` and irreducible as a `(𝔤, K∞)`-module. The conclusion is that
  there is an integral diagonal grading `c : Places → Fin n → ℤ`, injective at every place,
  such that for every vector `v` of the dual coefficient `ξ^∨` satisfying the highest weight
  conditions for `c` (`Langlands.Archimedean.Kostant.IsProductHighestWeightVectorFor`, for the
  dual of `D.coefficientLie coeff` composed with the pair inclusion) with weight `ν`:
  1. the space `harrisCompactHighestWeightSpace` for the weight
     `ν + harrisPositiveNoncompactRootSum d₀ c` has dimension one;
  2. for every diagonal weight `μ`, every nonzero vector of
     `harrisCompactHighestWeightSpace` for `μ` satisfies
     `μ = ν + harrisPositiveNoncompactRootSum d₀ c + ∑ N(i, a, b) (e_a − e_b)` at each place
     `i`, with natural numbers `N(i, a, b)` that vanish unless `c i b < c i a`.

## Relation to Borel–Wallach II.5.2

The module `Langlands.Shimura.PEL.HarrisPacketSummandRestriction` realizes the Hilbert closure
of `S` as a representation `harrisSummandAction` of the multiplier-one subgroup, the kernel of
the similitude multiplier. It is topologically irreducible
(`isTopologicallyIrreducible_harrisSummandAction`), its compact-finite matrix coefficients
inherit the integrability bound of the packet member (`memLp_harrisSummandAction`), and its
compact-finite vectors are those of `S` (`isFiniteVector_harrisSummandAction_iff`). At the
archimedean places the multiplier-one group is a product of `U(n − 1, 1)` at the distinguished
place and compact unitary groups `U(n)` at the others; it is connected and its centre is
compact. So the closure of `S` is a discrete series of this group. Its compact Cartan subgroup
is the diagonal torus, and through `harrisPacketUnitaryPairInclusion` its complexified Lie
algebra is `∏ 𝔤𝔩_n(ℂ)`, its complexified compact Lie algebra is `harrisUnitaryCompactLie` and
its compact Cartan subalgebra is the diagonal.

The packet member has the infinitesimal character of `ξ^∨`. Choose `c` integral and regular
in the chamber of the Harish-Chandra parameter `λ`, so that the positive system of `λ` is the
set of roots positive on `c`, and let `ν` be the `c`-highest weight of `ξ^∨`. Then
`λ = ν + ρ`, since both are dominant regular for the same positive system and lie in one
orbit of the complex Weyl group. The lowest weight `λ + ρ − 2ρ_k` of Borel–Wallach is
therefore `ν + 2ρ_n`, which is `ν + harrisPositiveNoncompactRootSum d₀ c` coordinatewise. At
the compact places there are no noncompact roots, and the tensor factor of the summand at
such a place is the corresponding factor of `ξ^∨`. Conclusion 1 is the multiplicity one of II.5.2: a highest weight vector of weight
`ν + 2ρ_n` generates a compact type of that highest weight, and by the second part of II.5.2
every compact type with this highest weight is the lowest one. Conclusion 2 is the second
part of II.5.2.

The proof of Borel–Wallach II.5.3 (b), printed p. 41, compares this lowest weight with the
weights of `Λ^q(𝔲/𝔨) ⊗ ξ^∨`, where `𝔲 = ∏ 𝔤𝔩_n(ℂ)` and `𝔨 = harrisUnitaryCompactLie`; this is
the step of `HarrisPacketSummandCohomologyStatement` in degree `n − 1` that uses the lowest
compact type.

## Why the general form is not stated here

The general statement, S6.6 `DiscreteSeriesLowestKTypeStatement` of the design note
`notes/representation/real-reductive-groups-design.md`, is phrased with the compact Cartan
subgroup of a general real reductive group, its roots and the highest weights of `K`-types.
At Library commit `01946711ddd87d49aff15e8ce591833a40530b63` the directory
`Langlands/Representation/RealReductive/` contains only the module
`Langlands.Representation.RealReductive.Basic` (the structure, its Cartan involution and
maximal compact subgroup), where none of these is defined. The statement here uses the
matrix unitary pair `harrisUnitaryStabilizerPair` already in the Library, whose roots and
compact root spaces are matrix units. The design note describes how it follows from S6.6
applied to the multiplier-one realization of `S`.
