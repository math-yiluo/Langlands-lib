# Henselian fields with a G-ring valuation ring are algebraically closed in their completion

`henselianGRingAlgebraicallyClosedInCompletion` proves
`HenselianGRingAlgebraicallyClosedInCompletionStatement` (from
`Langlands/AlgebraicGeometry/AlgebraicSpace/HenselianGRingCompletionStatement.lean`).
Let `K` be a non-archimedean nontrivially normed field that is henselian in Conrad's
sense (`IsHenselianValuedField K`), and let `O` be its valuation ring, the closed unit
ball. If `O` is a G-ring (`IsGRing O`), then the algebraic closure of `K` in its
completion `K̂ = UniformSpace.Completion K` is `⊥`.

This is the excellent-valuation-ring case of the remark after Corollary 5.12 in Brian
Conrad, *Weil and Grothendieck approaches to adelic points* (December 31, 2011),
printed p.20, under the G-ring part of excellence. The registered source is
`conrad-2011-weil-grothendieck-adelic-points`, SHA-256
`fe4a9193aff4ef575665b40971f3da32f850a74d87b3f2d0fa28bba26b9cbabb`. Conrad gives no
argument for the remark. The proof below is the standard one: separable elements are
handled by the henselian hypothesis, and purely inseparable elements by the reducedness
of the geometric generic formal fibre.

## Outline

Let `p` be the characteristic of `K`. If `p = 0`, the theorem is
`henselianCharZeroAlgebraicallyClosedInCompletion`. Let `p` be prime, and let `x ∈ K̂`
be algebraic over `K`.

1. The minimal polynomial of `x` is `g(X ^ p ^ n)` for a separable polynomial `g` and
   some `n` (`Irreducible.hasSeparableContraction`). So `x ^ p ^ n` is separable over
   `K`, and it lies in `K` by `henselianSeparablyClosedInCompletion`.
2. If `b ∈ K` and `β ∈ K̂` satisfy `β ^ p = b`, then `β ∈ K`. By induction on `n` this
   gives `x ∈ K`.

Step 2 is the content of the G-ring hypothesis. The rest of this page explains it.

## Regular rings are reduced

`isReduced_of_isRegularRing`: a regular ring `R` (Mathlib's `IsRegularRing`) is reduced.
Reducedness is checked on the localizations at maximal ideals
(`isReduced_ofLocalizationMaximal`). These are regular local rings, and a regular local
ring is a domain (`IsRegularLocalRing.isDomainFLT`, from
`Langlands/AnthropicFLT/Theorems/Thm_IsRegularLocalRing_isDomain.lean`).

## A `p`-th root in a geometrically reduced algebra

`exists_pow_eq_of_reduced_tensor`: let `k` be a field of characteristic `p` and `F` a
nonzero `k`-algebra such that `k' ⊗[k] F` is reduced for every finite purely inseparable
extension `k'` of `k`. If `b ∈ k` and `y ∈ F` satisfy `y ^ p = b`, then `b` has a `p`-th
root in `k`.

Suppose `b` has no `p`-th root in `k`. Then `X ^ p - b` is irreducible over `k`
(`X_pow_sub_C_irreducible_of_prime`), and `k' = k[X]/(X ^ p - b)` (Mathlib's
`AdjoinRoot`) is a field, finite over `k`. Let `r ∈ k'` be the class of `X`, so
`r ^ p = b`. Every element of `k'` is a polynomial in `r`, so its `p`-th power lies in
`k`; hence `k'` is purely inseparable over `k` (`isPurelyInseparable_iff_pow_mem`). By
hypothesis `k' ⊗[k] F` is reduced. In this ring of characteristic `p`,

`(r ⊗ 1 - 1 ⊗ y) ^ p = r ^ p ⊗ 1 - 1 ⊗ y ^ p = b ⊗ 1 - 1 ⊗ b = 0`,

so `r ⊗ 1 = 1 ⊗ y`. Since `r` does not lie in the line `k · 1 ⊆ k'`, there is a
`k`-linear functional `f : k' → k` with `f(1) = 0` and `f(r) ≠ 0`
(`Submodule.exists_le_ker_of_notMem`). Applying `f ⊗ id : k' ⊗[k] F → k ⊗[k] F = F` to
the equality gives `f(r) · 1 = f(1) · y = 0` in `F`. As `F` is nonzero and `k` is a
field, `f(r) = 0`, a contradiction.

## The generic formal fibre

`exists_pow_eq_of_regularAlgebra`: let `A` be a local domain of characteristic `p` with
maximal ideal `m`, and suppose that the completion `Â = AdicCompletion m A` is a regular
`A`-algebra (`RegularAlgebra A Â`: flat with geometrically regular fibres). Let `b ∈ A`,
and let `a : ℕ → A` satisfy `a (n + 1) - a n ∈ m ^ n` and `a n ^ p - b ∈ m ^ n` for all
`n`. Then the image of `b` in the fraction field `κ(0)` of `A` (the residue field
`(⊥ : Ideal A).ResidueField` of the zero ideal) is a `p`-th power.

The sequence `a` is an adic Cauchy sequence. It defines an element `ŷ ∈ Â`, and
`ŷ ^ p = b` in `Â`, since this holds modulo every `m ^ n` (`AdicCompletion.ext_evalₐ`).
The generic formal fibre is `F = κ(0) ⊗[A] Â` (`(⊥ : Ideal A).Fiber Â`). It is nonzero:
`Â` is nonzero because it maps onto `A/m`, and `Â = A ⊗[A] Â → κ(0) ⊗[A] Â` is
injective because `A → κ(0)` is injective and `Â` is flat over `A`. For every finite
purely inseparable extension `k'` of `κ(0)` the ring `k' ⊗ F` is regular by hypothesis,
hence reduced. The element `1 ⊗ ŷ` of `F` has `p`-th power the image of `b`. So
`exists_pow_eq_of_reduced_tensor` applies with `k = κ(0)`.

## Local G-domains

`exists_pow_eq_of_isGRing_local`: let `R` be a local domain of characteristic `p` that
is a G-ring, and let `φ : R → L` be an injective ring map to a field. With `b` and `a`
as above (for the maximal ideal of `R`), `φ(b)` is a `p`-th power in `L`.

The G-ring hypothesis is about the localization `A = R_m` at the maximal ideal `m` and
its completion: `IsGRing R` gives `RegularAlgebra A Â`. The map `R → A` is injective
and carries `m ^ n` into the `n`-th power of the maximal ideal of `A`
(`IsLocalization.AtPrime.map_eq_maximalIdeal`). So the previous result applies to the
images of `b` and `a` in `A` and gives `c ∈ κ(0)` with `c ^ p = b`. Since `φ` is
injective, it extends to an injective map `g : A → L` (`IsLocalization.lift`), and then
to `κ(0) → L` (`Ideal.ResidueField.lift`). The image of `c` in `L` is a `p`-th root of
`φ(b)`.

## The valued field

`exists_pow_eq_of_isGRing`: let `K` be non-archimedean of characteristic `p` with
valuation ring `O`, a G-ring. If `b ∈ K` has `‖b‖ ≤ 1` and `β ∈ K̂` satisfies
`β ^ p = b`, then `b` is a `p`-th power in `K`.

The ring `O` is local (`HenselianValuationRing.isLocalRing`), and its maximal ideal `m`
is the open unit ball (`HenselianValuationRing.nonunit_iff`; both are in
`Langlands/AlgebraicGeometry/PointTopology/HenselianValuationRingProof.lean`). Choose `π ∈ K` with
`0 < ‖π‖ < 1`. If `x ∈ O` has `‖x‖ ≤ ‖π‖ ^ n`, then `x = π ^ n · (x / π ^ n)` with
`x / π ^ n ∈ O`, so `x ∈ m ^ n`.

Since `‖β‖ ^ p = ‖b‖ ≤ 1`, we have `‖β‖ ≤ 1`. As `K` is dense in `K̂`, choose
`a n ∈ K` with `‖β - a n‖ < ‖π‖ ^ n`. The completion is ultrametric (the instance
`completion_isUltrametricDist` in `Langlands/Analysis/UltrametricCompletion.lean`),
so:

- `‖a n‖ ≤ max ‖β‖ ‖β - a n‖ ≤ 1`, so `a n ∈ O`;
- `‖a (n + 1) - a n‖ ≤ max ‖β - a n‖ ‖β - a (n + 1)‖ ≤ ‖π‖ ^ n`, so
  `a (n + 1) - a n ∈ m ^ n`;
- `a n ^ p - b = (a n - β) ^ p` in `K̂`, of norm `‖β - a n‖ ^ p ≤ ‖β - a n‖ ≤ ‖π‖ ^ n`,
  so `a n ^ p - b ∈ m ^ n`.

Now `exists_pow_eq_of_isGRing_local` applies to `R = O` and the inclusion `O → K`.

## The main theorem

Let `p` be prime. First, every `β ∈ K̂` with `β ^ p = b ∈ K` lies in `K`. If
`‖b‖ ≤ 1`, the previous result gives `c ∈ K` with `c ^ p = b`; then
`(c - β) ^ p = c ^ p - β ^ p = 0` in the field `K̂`, so `β = c`. If `‖b‖ > 1`, apply
this to `b⁻¹` and `β⁻¹`.

By induction on `n`, every `x ∈ K̂` with `x ^ p ^ n ∈ K` lies in `K`: for `n + 1`, the
element `x ^ p ^ n` has `p`-th power in `K`, so it lies in `K`.

Finally, let `x ∈ K̂` be algebraic over `K`. As in Mathlib's proof of
`isPurelyInseparable_iff_pow_mem`, the minimal polynomial of `x` has a separable
contraction `g` with `expand K (p ^ n) g = minpoly K x`, so `x ^ p ^ n` is a root of
the separable polynomial `g` and is separable over `K`. By
`henselianSeparablyClosedInCompletion` (from
`Langlands/AlgebraicGeometry/PointTopology/HenselianEtalePointProof.lean`) it lies in
`K`. Hence `x ∈ K`.

## Remarks

Only the fibre over the zero ideal of the completion of `O_m` is used, and only its
reducedness after finite purely inseparable extensions. The henselian hypothesis is
used only for separable elements.
