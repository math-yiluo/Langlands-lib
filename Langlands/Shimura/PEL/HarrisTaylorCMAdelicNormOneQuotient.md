# The norm-one adelic quotient of the Harris similitude group

Let `G` be the rational similitude group of Harris's unitary data `D`.
Its adelic points are written as `G(ℝ) × G(𝔸_f)`, with `G(ℝ)` in
Harris's matrix chart (`HarrisRealGroup`). Let `ν` be the similitude
factor (multiplier).

## Definitions

- `cmHarrisAdelicMultiplierNorm`: the continuous character
  `N(t, g) = |ν(t)| · ‖ν(g)‖_f` of `G(ℝ) × G(𝔸_f)`, where `‖·‖_f` is the
  finite idele absolute value of `ℚ` (`IdeleAbsoluteValue.finiteValue`).
  It is the adelic absolute value of the multiplier, and it is positive
  (`cmHarrisAdelicMultiplierNorm_pos`).
- `cmHarrisAdelicNormOne`: its kernel, written `G(𝔸)¹` in this file and
  the modules that use it. This is the kernel of the single character
  `|ν|_𝔸`, not the intersection over all rational characters.
  `isClosed_cmHarrisAdelicNormOne` proves that it is closed.
- `cmHarrisAdelicDiagonal`: the diagonal embedding of the rational
  similitudes, `c ↦ (C.rationalMap c, finiteAdelicDiagonal c)`.
- `cmHarrisAdelicRationalLattice`: the rational points as a subgroup of
  `G(𝔸)¹`. They lie in `G(𝔸)¹` by the product formula
  (`cmHarrisAdelicMultiplierNorm_diagonal`: `|q| · |q|⁻¹ = 1` for the
  rational multiplier `q`).
- `cmHarrisAdelicNormRoot p`: the positive square root of
  `N(p)⁻¹`, as a real unit. It depends continuously on `p`
  (`continuous_cmHarrisAdelicNormRoot`).

## Results

- `cmHarrisAdelic_topology`: `G(ℝ) × G(𝔸_f)` is locally compact,
  second countable and Hausdorff. It is homeomorphic to the adelic points
  of the rational group scheme (`harrisAdelicHomeomorph`). Hence `G(𝔸)¹`
  is locally compact, second countable, Hausdorff and Polish; it carries
  its Borel σ-algebra (the instances `cmHarrisAdelicNormOne_*`).
- `isDiscrete_cmHarrisAdelicDiagonal_range`,
  `isDiscrete_cmHarrisAdelicRationalLattice`: the rational points are
  discrete in `G(ℝ) × G(𝔸_f)` and in `G(𝔸)¹`. They correspond to the
  rational subgroup of the adelic points
  (`harrisAdelicHomeomorph_rational`), which is discrete by
  `isDiscrete_rationalSubgroup`.
- `compactSpace_cmHarrisAdelicNormOneQuotient`: if `A` is a division
  algebra, then `G(ℚ) \ G(𝔸)¹` is compact.

This is the compactness theorem of reduction theory: `G(𝔸)¹ / G(k)` is
compact when `G` is anisotropic modulo its centre (Springer, *Reduction
theory over global fields*, 1994, §2.1 (C), printed p. 212,
`springer-1994-reduction-global-fields`). Here it is stated for the
kernel `G(𝔸)¹` of the single character `|ν|_𝔸` of the similitude group.

## Proof of compactness

The Library proves the compactness statement for Borel's norm-one
subgroup `N₀`, the intersection of the kernels of the absolute values of
all rational characters. For a division algebra there is a compact set
`Ω ⊆ N₀` whose rational translates cover `N₀`
(`hasCompactNormOneRationalCover`). The adelic group is the product of
`N₀` and the positive points `Z(a)` of the split centre
(`RestrictionSplitCentre.intrinsicNormOneDecomposition`). The positive
points are central, have trivial finite-adelic component and real
component in `K∞`.

Let `y ∈ G(𝔸)¹` and write it as `Z(a) · w` with `w ∈ N₀`. Choose a
rational `c` with `c w ∈ Ω`. Then `c · y = Z(a) · (c w)`, and the real
component `k` of `Z(a)` lies in `K∞`. By
`harrisKInfinityUnitaryProjection_inclusion`, `k` is the central scalar
`√|ν(k)|` times the image of a compact unitary element `κ`. Both `c · y`
and `y` lie in `G(𝔸)¹`, so `|ν(k)| · N(c w) = 1`, and the scalar equals
`cmHarrisAdelicNormRoot (c w)`. Hence `c · y = ψ(c w, κ)`, where
`ψ(ω, κ) = (z(cmHarrisAdelicNormRoot ω) · j(κ), 1) · ω` is continuous on
`N₀ × K_c`. The compact image of `Ω × K_c` under `ψ`, intersected with
the closed subgroup `G(𝔸)¹`, therefore surjects onto the quotient.
