# Weak integrals in complete locally convex complex spaces

Module: `Langlands.Analysis.LocallyConvexWeakIntegral`.

Mathlib's Bochner integral needs a normed codomain. Representations of real reductive
groups on Fréchet spaces need integrals `∫ c(k) π(k) w dk` with values in a complete
Hausdorff locally convex space. This module provides them as *weak* (Pettis-type)
integrals, defined through continuous linear functionals. This is the classical definition
(for example Bourbaki, *Intégration*, Chap. III, §3, or Rudin, *Functional Analysis*,
2nd ed., Definition 3.26 and Theorem 3.27). The existence proofs adapt Rudin's
finite-intersection argument; the section *Existence* below states how their hypotheses
differ from those of Rudin's theorem.

## Definitions

- `HasWeakIntegral μ f v`: for every `ℓ : StrongDual ℂ E`, the function `x ↦ ℓ (f x)` is
  `μ`-integrable and `ℓ v = ∫ ℓ (f x) dμ`.
- `weakIntegral μ f`: a chosen `v` with `HasWeakIntegral μ f v` if one exists, and `0`
  otherwise.

## Algebraic properties

These hold for any topological complex vector space `E`: `HasWeakIntegral.add`,
`.const_smul`, `.neg`, `.sub`, `.finset_sum`, `.congr_ae`, `hasWeakIntegral_zero`,
`hasWeakIntegral_smul_const` (`∫ φ(x) w = (∫ φ) w` for integrable scalar `φ`), and
`HasWeakIntegral.map` (a continuous linear map `T` carries a weak integral of `f` to one
of `T ∘ f`).

## Uniqueness and closed subspaces

In a Hausdorff locally convex space `E` (with `[Module ℝ E] [IsScalarTower ℝ ℂ E]
[LocallyConvexSpace ℝ E]`), continuous complex functionals separate points by
Hahn–Banach (`RCLike.geometric_hahn_banach_point_point`). Hence:

- `HasWeakIntegral.unique`: a weak integral is unique, and `HasWeakIntegral.weakIntegral_eq`
  identifies `weakIntegral μ f` with it.
- `HasWeakIntegral.mem_of_ae_mem`: if `f x` lies almost everywhere in a closed complex
  subspace `S`, so does the weak integral. The proof uses
  `mem_topologicalClosure_of_forall_complex_annihilator` from
  `Langlands.Analysis.ComplexSubmoduleClosure`: a vector killed by every functional that
  kills `S` lies in the closure of `S`.

## Existence

- `isCompact_closedConvexHull`: in a complete locally convex space, the closed convex hull
  of a compact set is compact (`TotallyBounded.convexHull` and completeness).

The next two results share three hypotheses on `f : X → E` and a set `C ⊆ E`:
`closedConvexHull ℝ C` is compact, `f x ∈ C` for almost every `x`, and `ℓ ∘ f` is
integrable for every continuous complex-linear functional `ℓ`. The proofs adapt the
finite-intersection argument of Rudin, *Functional Analysis*, 2nd ed., Theorem 3.27, to this
setting. Rudin's theorem itself assumes that the continuous dual of `E` separates points, that
the source is a compact Hausdorff space carrying a Borel probability measure, and that `f` is
continuous with the closed convex hull of its image compact; scalar integrability of `ℓ ∘ f` is
part of his Definition 3.26 of the weak integral. Here the integrand need only be scalar
integrable with almost all values in `C`, and finite measures are reduced to probability
measures by normalisation.

- `exists_mem_closedConvexHull_forall_mem_finset_eq`: for a probability measure, each finite
  set `u` of functionals is matched by a point `y ∈ closedConvexHull ℝ C`, that is
  `ℓ y = ∫ ℓ ∘ f` for all `ℓ ∈ u`. The proof maps to `ℂ^u` by the functionals, where the
  image of the hull is compact and convex, and uses `Convex.integral_mem`.
- `exists_hasWeakIntegral_of_isCompact_closedConvexHull`: for a finite measure and Hausdorff
  `E`, a weak integral exists. After normalising the measure to a probability measure (the
  zero measure is trivial), the sets of points of the hull matching one functional are
  closed in a compact set and have the finite-intersection property by the previous lemma;
  a common point, rescaled by the total mass, is a weak integral.
- `exists_hasWeakIntegral_of_continuous_hasCompactSupport` and
  `hasWeakIntegral_weakIntegral_of_continuous_hasCompactSupport`: let `E` be complete and
  Hausdorff, let `X` be a topological space whose open sets are measurable, and let `μ` be
  finite on compact sets. Then a continuous, compactly supported `f` has a weak integral,
  and `weakIntegral μ f` is one. Proof: each `ℓ ∘ f` is continuous with compact support,
  hence integrable; the range of `f` is compact, so its closed convex hull is compact; apply
  the previous lemma to the finite measure `μ` restricted to the support of `f`.

## Seminorm estimates and continuity

- `HasWeakIntegral.seminorm_le`: for a continuous real seminorm `p` such that `p ∘ f` is
  integrable, `p (∫ f) ≤ ∫ p ∘ f`. Proof: keep `p ∘ f` integrable and suppose that
  `∫ p ∘ f < p (∫ f)`; choose `r` with `∫ p ∘ f < r < p (∫ f)`. The closed `p`-ball of radius `r` is closed and convex and does not
  contain `∫ f`, so Hahn–Banach (`RCLike.geometric_hahn_banach_closed_point`) gives a
  continuous functional `ℓ` and `u` with `re ℓ < u` on the ball and `re ℓ (∫ f) > u`. Then
  `re ℓ ≤ (u / r) p` everywhere (by scaling into the ball), so
  `re ℓ (∫ f) = ∫ re ℓ ∘ f ≤ (u / r) ∫ p ∘ f < u`, a contradiction.
- `exists_continuous_seminorm_ball_subset`, `tendsto_nhds_iff_seminorm`: the continuous
  real seminorms describe the neighbourhoods of a locally convex space.
- `seminorm_complex_smul_le`: `p (z • y) ≤ ‖z‖ * (p y + p (I • y))` for a real seminorm `p`
  and `z : ℂ`. `continuous_seminorm_add_I` gives the continuity of `y ↦ p y + p (I • y)`.
- `continuous_weakIntegral_of_continuous_uncurry`: let `μ` be finite on compact sets (in a
  Hausdorff space `X` whose open sets are measurable), and let `E` be complete and
  Hausdorff. If `F : Y → X → E` is jointly continuous and every `F y` vanishes outside a
  fixed compact set `C`, then `y ↦ weakIntegral μ (F y)` is continuous.
  Proof: fix `y₀`, a continuous seminorm `p` and `ε > 0`, and put `M = μ(C)`. By joint
  continuity each `x ∈ C` has a neighbourhood of `y₀` on which
  `p (F y x - F y₀ x) < ε / (M + 1)`; compactness of `C`
  (`IsCompact.eventually_forall_of_forall_eventually`) makes this bound hold for all
  `x ∈ C` at once, for `y` near `y₀`. Both integrals exist since the integrands are
  continuous with compact support. The seminorm estimate then gives
  `p (∫ F y - ∫ F y₀) ≤ ∫_C p (F y x - F y₀ x) dμ ≤ M ε / (M + 1) < ε`.
