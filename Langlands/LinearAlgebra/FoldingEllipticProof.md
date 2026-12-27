# Elliptic proportions under folding

Module `Langlands.LinearAlgebra.FoldingEllipticProof`, namespace
`Langlands.LinearAlgebra.FoldingElliptic`, building on
`Langlands.LinearAlgebra.FoldingEllipticDominance`.

The final theorem `Langlands.LinearAlgebra.foldingElliptic` proves
`FoldingEllipticStatement`. It combines the three compatibility hypotheses
into `IsBasedAut` and takes the entire simple support in
`IsBasedAut.card_ellipticSet_support`. By `parabolic_support_eq` the
corresponding parabolic subgroup is the full reflection group. The two
fixed sets in the statement are then the underlying sets of `twistedFixed`
and `fixedPoints`, with `fixedFace` giving the prescribed subspace in both
counts.

## The identity

Let `P : RootPairing ι ℤ M N` be a finite reduced root pairing with base `b` and reflection
group `W = reflectionGroup P`, and let `θ` be an automorphism of `M` permuting roots and coroots
through `σ` and preserving `b` (`IsBasedAut P b θ σ`). For a set `K` of indices put

- `fixedFace P θ K = {x | θ x = x ∧ ∀ k ∈ K, P.coroot' k x = 0}`;
- `twistedFixed θ w = {x | w (θ x) = x}`, the fixed points of `w ∘ θ`;
- `fixedPoints θ v = {x | θ x = x ∧ v x = x}`;
- `fixedParabolic P θ K`, the elements of `parabolic P K` commuting with `θ`;
- `ellipticSet P θ K`: the `w ∈ parabolic P K` with `twistedFixed θ w = fixedFace P θ K`;
- `fixedEllipticSet P θ K`: the `w ∈ fixedParabolic P θ K` with
  `fixedPoints θ w = fixedFace P θ K`.

The fixed points of `w ∘ θ` for `w ∈ parabolic P K` always contain `fixedFace P θ K`; the
elliptic elements are those for which they are no larger. `IsBasedAut.card_ellipticSet_support`
proves

`#ellipticSet P θ S · #fixedParabolic P θ S = #fixedEllipticSet P θ S · #parabolic P S`

for `S = b.support`, where `parabolic P S = reflectionGroup P` (`parabolic_support_eq`). In
words: the proportion of `w ∈ W` for which `w θ` is elliptic equals the proportion of elements
of the centraliser `W^θ` that are elliptic on the `θ`-fixed lattice. Cardinalities are
`Nat.card`. `IsBasedAut.card_ellipticSet_mul` proves the same identity for every `σ`-stable
`J ⊆ b.support`, with `parabolic P J` in place of `W`.

Arthur, *Unipotent automorphic representations: global motivation* (1990), §8, proves
`A(W', ε') = A(W, ε)` (Lemma 8.6), where `A(W, ε) = |W°|⁻¹ ∑_{w ∈ W_reg} ε(w)` is a signed
proportion of regular elements of a Weyl set, by an induction over standard tori. The identity
here is the unsigned statement about the proportions of elliptic elements, in the same setting
of a based automorphism of a root datum.

## The Lean proof

1. **Generic points** (`exists_generic`). A subgroup `F ≤ M` contains a point `x` such that each
   of finitely many linear forms vanishing at `x` vanishes on `F`: given such a point `x` for a
   finite set of forms, and `y ∈ F` with `f y ≠ 0` for one more form `f`, the point
   `n • x + y` works for `n` larger than all `|f_i y|`.

2. **Decomposition** (`IsBasedAut.exists_twistedFixed_eq`, `IsBasedAut.exists_fixedPoints_eq`).
   For `σ`-stable `J ⊆ b.support` and `w ∈ parabolic P J` there are a `σ`-stable `K ⊆ J` and
   `u ∈ parabolic P J` with `u '' twistedFixed θ w = fixedFace P θ K`. Take a generic `x` in
   `twistedFixed θ w` and `u` with `u x` dominant on `J` (`exists_isDominantOn`); let `K` be
   the indices in `J` orthogonal to `u x`. The twisted conjugate
   `w' = u * w * (θ * u⁻¹ * θ⁻¹)` satisfies `twistedFixed θ w' = u '' twistedFixed θ w`
   (`twistedFixed_conj`) and `w' (θ (u x)) = u x`. Both `θ (u x)` and `u x` are dominant on `J`,
   so `θ (u x) = u x` (`apply_eq_of_isDominantOn`), `K` is stable and `w' ∈ parabolic P K`
   (`mem_parabolic_of_isDominantOn`). By genericity the coroots of `K` vanish on
   `twistedFixed θ w'`, and then `IsBasedAut.twistedFixed_eq_fixedFace` gives equality with
   `fixedFace P θ K`. The `θ`-fixed version uses `IsBasedAut.exists_fixed_isDominantOn` to take
   `u` commuting with `θ`, ordinary conjugation, and `fixedPoints_conj`.

3. **Localisation** (`IsBasedAut.mem_parabolic_of_twistedFixed_eq`,
   `IsBasedAut.mem_parabolic_of_fixedPoints_eq`). If `w ∈ parabolic P J` and its fixed space is
   `fixedFace P θ K`, then `w ∈ parabolic P K`: `faceVector b K` lies in `fixedFace P θ K` and
   the only indices of `J` orthogonal to it are those of `K`
   (`mem_parabolic_of_apply_faceVector`).

4. **Fibres** (`IsBasedAut.card_twisted_fiber`, `IsBasedAut.card_fixed_fiber`). For fixed `K`
   and `u`, the elements `w ∈ parabolic P J` with `u '' twistedFixed θ w = fixedFace P θ K` are
   in bijection with `ellipticSet P θ K` by `w ↦ u * w * (θ * u⁻¹ * θ⁻¹)`; similarly on the
   `θ`-fixed side with `v ↦ u * v * u⁻¹`.

5. **Double counting** (`card_eq_mul_sum`, an abstract lemma about a group `H` acting on a
   type `Y` through a map `act` with `act (u * v) = act u ∘ act v`). If every `x ∈ X` has a pair
   `(K, u)` with `act u (F x) = A K`, and every pair `(K, u)` has exactly `e K` such `x`, then
   `#X = #H · ∑_K e K / pairCount act A K`, where `pairCount act A K` counts the pairs
   `(K', v)` with `act v (A K) = A K'`. Indeed the pairs of a fixed `x` are in bijection with
   those counted by `pairCount act A K` for any one of them, so weighting the pairs by
   `1 / pairCount` and summing first over `x`, then over `(K, u)`, gives both sides. Applied
   to both sides with `H = X = parabolic P J`, respectively `H = X = fixedParabolic P θ J`,
   acting by images, this gives
   `∑_K #ellipticSet P θ K / c K = 1 = ∑_K #fixedEllipticSet P θ K / c' K`, the sums running
   over the stable `K ⊆ J`.

6. **Chamber count** (`IsBasedAut.chamber_count`, summed with `pairCount_eq_sum`):
   `c K · #fixedParabolic P θ K = c' K · #parabolic P K`. For a fixed target `K₂`, the elements
   `x ∈ parabolic P J` with `x '' fixedFace P θ K = fixedFace P θ K₂` are the products `m * u`
   with `u ∈ parabolic P K` and `m` in the set `C` of those `x` for which `x⁻¹ (rho2 b)` is
   dominant on `K`, uniquely (`eq_of_isDominantOn_inv_rho2`, using that `rho2 b` is regular).
   Every `m ∈ C` commutes with `θ`: `m⁻¹ * (θ * m * θ⁻¹)` fixes `faceVector b K`, hence lies in
   `parabolic P K`, and `θ * m * θ⁻¹` is again in `C`. So the elements commuting with `θ` are
   the products `m * u` with `m ∈ C` and `u ∈ fixedParabolic P θ K`.

7. **Induction** (`IsBasedAut.card_ellipticSet_mul`), on the cardinality of `J`. For stable
   `K ⊊ J` the induction hypothesis and the chamber count give equal terms
   `#ellipticSet P θ K / c K = #fixedEllipticSet P θ K / c' K` (`div_eq_div_of_mul_eq`). The
   two sums both equal `1`, so the terms for `K = J` agree too, and the chamber count for
   `K = J` turns this into the identity for `J` (`mul_eq_mul_of_div_eq`).
