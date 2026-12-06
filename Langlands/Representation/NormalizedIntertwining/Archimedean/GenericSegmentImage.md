# Images of longest archimedean intertwining operators on segments of a generic unitary block

## Statement

`GenericSegmentImageStatement` is the conjunction of
`GenericSegmentImageFor ℝ realParameterSystem` and
`GenericSegmentImageFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its parameter
system `S`, `GenericSegmentImageFor F S` says the following. Let `c ∈ Fˣ` and let `π` be a
block of `GL_{n+1}(F)` that is irreducible, admissible, unitarizable (`S.IsUnitarizable`:
the Library's `IsRealUnitarizableGKModule` or `IsComplexUnitarizableGKModule`) and generic
(`S.IsGeneric`: the Library's `IsRealGenericGKModule` or `IsComplexGenericGKModule`).
Suppose `π ≅ δ_1[v_1] × ⋯ × δ_q[v_q]` (`IsProductPresentation π C δ v` for a block shape
`C` of `n + 1`), with `δ_l` irreducible admissible discrete series in the sense of MW §I.3
(`IsDiscreteSeriesBlock S (δ l) t` for some `t`), `v_1 ≥ ⋯ ≥ v_q` (`Antitone v`) and
`|v_l| < 1/2`. Let `a ∈ ℝ`, `k ∈ ℕ` and `b = a + k`. Consider the uniform block shape
`BlockShape.uniform (k + 1) (n + 1)` of `(k + 1)(n + 1)`, the blocks `π, …, π` and the
parameter `(b, b - 1, …, a)` (coordinate `j` equal to `a + k - j`), and let
`w = Fin.revPerm`, the longest element of `S_{k+1}`. Then, for the additive character
`ψ_c`:

- `N(w, π ⊗ ⋯ ⊗ π, ·)` is holomorphic at `(b, …, a)` (`IsNormalizedHolomorphicAt S c`).
  This is MW's `N(w, π[b] ⊗ ⋯ ⊗ π[a], 0)`, the twists being carried by the parameter.
- There exists a family of blocks `J_l` of ranks `(k + 1) N_l`, where `N_l = C.size l`.
  Each `J_l` realizes `J(δ_l, v_l + a, v_l + b)` via a surjective intertwiner out of
  `δ_l[v_l + b] × ⋯ × δ_l[v_l + a]` (`IsSegmentQuotient (J l) (δ l) k _ _ (v l + a)`).
- For every value `A` at that point (`IsNormalizedValue S c`), the image of `A` is
  irreducible (`HasIrreducibleImage`).
- The image of `A`, inside the `(𝔤, K)`-module of `I(wπ, w(b, …, a))`, is isomorphic
  (`IsIsomorphicToRange`) to the `(𝔤, K)`-module of the block induction `J_1 × ⋯ × J_q`
  at parameter `0`, for the shape `scaledShape C (k + 1)`, for every family of quotient
  blocks as above.

`scaledShape C r` is the shape `(r N_1, …, r N_q)` of `r n` for a shape `(N_1, …, N_q)` of
`n`, from the module `Langlands.Representation.NormalizedIntertwining.GenericSegmentImage`
(the `p`-adic counterpart of this statement). `HasIrreducibleImage`,
`IsIsomorphicToRange`, `IsProductPresentation` and `IsSegmentQuotient` are those of the
module `Langlands.Representation.NormalizedIntertwining.Archimedean.Presentations`; the
blocks,
presentations, holomorphy and values, and the operators `N(σ, π, s)` are those of the
modules `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.11, printed p. 640, the assertions before the Proposition. For `π` unitary
  with a Whittaker model, the terms attached to `π` in §I.10 have `b_i = 0`, so
  `π ≅ δ_1[v_1] × ⋯ × δ_q[v_q]` with `-1/2 < v_i < 1/2`, ordered so that
  `v_1 ≥ ⋯ ≥ v_q`. For a real segment `[a, b]` with `p = b - a + 1` and `w` the longest
  element of `S_p`, the operator `N(w, π[b] ⊗ ⋯ ⊗ π[a], 0)` is defined. Its image
  `J(π, a, b)` is irreducible (MW refer to Jacquet [J], Proposition 2.2) and isomorphic to
  `J(δ_1, v_1 + a, v_1 + b) × ⋯ × J(δ_q, v_q + a, v_q + b)`. MW prove these assertions in
  the course of the proof of the Proposition of §I.11. `J(δ, a, b)` is the irreducible
  quotient of `δ[b] × ⋯ × δ[a]` of §I.5, printed p. 612.
- H. Jacquet, *On the residual spectrum of GL(n)*, in: Lie Group Representations II,
  Lecture Notes in Math. 1041 (1984), Proposition 2.2, as cited by MW.

## Remarks

- MW's segment has `b - a ∈ ℕ`; here `b = a + k`. The ordering `v_1 ≥ ⋯ ≥ v_q` is MW's
  normalization.
- The statement asserts the isomorphism for every choice of the blocks `J_l`; each is
  determined up to isomorphism of `(𝔤, K)`-modules as the irreducible quotient of
  `δ_l[v_l + b] × ⋯ × δ_l[v_l + a]`, when that quotient is unique.
- MW's §I.11 treats archimedean and non-archimedean `F` alike; this module is the case
  `F = ℝ` and `F = ℂ`.
- This module states the property and does not prove it.
