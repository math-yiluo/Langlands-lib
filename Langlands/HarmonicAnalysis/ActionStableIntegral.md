# Scalar integrals stabilized relative to a group action

This module defines stabilization of a scalar integral over compact open additive subgroups
that are stable under a compact open subgroup of a group acting on the domain. It is the
stabilization notion of the Jacquet integrals in
`Langlands.Representation.Shahidi.LeviJacquetIntegral`, where the acting group is the upper
unipotent group of the Levi subgroup normalizing the integrated radical. That page explains
why the plain notion `HasStableIntegral` of `Langlands.HarmonicAnalysis.StableIntegral` is
too strong for Jacquet integrals beyond ranks `(1, 1)`, and why the restricted family of
truncations below is the one on which the classical argument gives a stable value.

All declarations are in `Langlands.HarmonicAnalysis`.

## Setting

`X` is a commutative additive group with a topology and a measurable space, and `μ` is a
measure on `X`; no Haar or normalization hypothesis is needed. `G` is a group with a
topology acting on `X` by additive automorphisms (`[DistribMulAction G X]`, so that
`γ • (x + y) = γ • x + γ • y`). The definitions need neither continuity of the action nor a
topological group structure on `G`; the Jacquet action of the application is continuous
in each element (it has a `ContinuousConstSMul` instance) and the acting group is a
topological group.

## Definitions

**`HasActionStableIntegral G μ f z`.** For `f : X → ℂ` and `z ∈ ℂ`: there are a compact
open subgroup `Γ₀` of `G` and a compact open additive subgroup `K₀` of `X` such that every
compact open additive subgroup `L` of `X` with

- `K₀ ⊆ L`, and
- `γ • L ⊆ L` for every `γ ∈ Γ₀`

satisfies both conditions: `f` is integrable on `L` for `μ`, and `∫_L f dμ = z`.

In symbols, `∃ Γ₀ K₀, ∀ L ⊇ K₀ with Γ₀ • L ⊆ L, f ∈ L¹(L, μ) ∧ ∫_L f dμ = z`. The
predicate needs a compact open subgroup `Γ₀` of `G`, so it never holds when `G` has
none (for example, the additive group of real numbers acting trivially on a one-point
group: the zero function has `HasStableIntegral` but not `HasActionStableIntegral`).
When `G` has a compact open subgroup, the admissible truncations are fewer than those of
`HasStableIntegral` (which takes every compact open `L ⊇ K₀`), and `HasStableIntegral`
implies the predicate. Integrability is required on every
admissible truncation, as in `HasStableIntegral`, so that the Bochner integral of a
divergent truncation cannot produce a spurious value.

**`HasCommonAdmissibleTruncations G X`.** Any two thresholds have a common admissible
truncation: for compact open subgroups `Γ₀`, `Γ₁` of `G` and compact open additive
subgroups `K₀`, `K₁` of `X`, there is a compact open additive subgroup `L` of `X` with
`K₀ ⊆ L`, `K₁ ⊆ L`, `Γ₀ • L ⊆ L` and `Γ₁ • L ⊆ L`. This is the hypothesis under which the
stabilized value is unique. For a trivial action it is the existence of a common compact
open upper bound of `K₀` and `K₁`, which `isCompact_sup_openAddSubgroup` supplies
(`K₀ + K₁`). For the Jacquet action it holds by the argument recorded in
`Langlands.Representation.Shahidi.LeviJacquetIntegral`; this module states it as a
hypothesis and does not prove it for any nontrivial action.

## Proved results

- `HasActionStableIntegral.unique`: under `HasCommonAdmissibleTruncations G X`, two
  stabilized values of `f` are equal. Both relations are evaluated at a common admissible
  truncation of their thresholds.
- `HasActionStableIntegral.congr`: pointwise equal functions have the same stabilized
  values.
- `HasActionStableIntegral.smul`: `c • f` stabilizes to `c • z`, with the same thresholds.
- `HasActionStableIntegral.zero`: given one compact open subgroup of `G` and one compact
  open additive subgroup of `X`, the zero function stabilizes to `0`.
- `HasActionStableIntegral.add`: if any two compact open subgroups of `G` lie in a third
  compact open subgroup, then `f + g` stabilizes to `z + w`. The new thresholds are that
  common upper bound `Γ` and `K₀ + K₁`: a truncation stable under `Γ` is stable under both
  old thresholds. For the upper unipotent groups of `GL_k` over a p-adic field the
  directedness hypothesis holds by the Library theorem
  `Langlands.GeneralLinear.upperUnipotentCompactContainment` (every compact subset of the
  upper unipotent group lies in a compact open subgroup), applied to `Γ₀ ∪ Γ₁`.
- `HasStableIntegral.hasActionStableIntegral`: if `G` has a compact open subgroup, then
  `HasStableIntegral μ f z` implies `HasActionStableIntegral G μ f z` (keep the additive
  threshold and take any compact open `Γ₀`).
- `hasActionStableIntegral_iff_of_trivial`: if `γ • x = x` for all `γ` and `x`, and `G` has
  a compact open subgroup, then `HasActionStableIntegral G μ f z ↔ HasStableIntegral μ f z`.
  Every additive subgroup is stable under a trivial action, so the restriction on `L`
  is empty.
- `hasActionStableIntegral_iff_and_of_trivial`: for a trivial action of an arbitrary `G`,
  `HasActionStableIntegral G μ f z` holds if and only if `HasStableIntegral μ f z` holds
  and `G` has a compact open subgroup. The forward direction reads the compact open
  subgroup off the threshold and applies the previous equivalence; the converse is
  `HasStableIntegral.hasActionStableIntegral`.
- `hasActionStableIntegral_iff_of_subsingleton`: the same equivalence when `G` is a
  subsingleton. Such a group acts trivially, and `G` itself is a compact open subgroup.

## Scope

The module asserts no stabilization of any particular function. It defines no linear
functional on a space of stabilizing functions; the Jacquet application uses only the
relation `HasActionStableIntegral` and, for uniqueness, the hypothesis
`HasCommonAdmissibleTruncations`.
