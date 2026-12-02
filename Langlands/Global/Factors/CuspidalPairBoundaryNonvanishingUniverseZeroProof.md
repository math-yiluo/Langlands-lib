# Proof of nonvanishing of partial cuspidal pair L-functions on `Re s = 1`

The module
`Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingUniverseZeroProof`
proves both forms of the boundary nonvanishing theorem.

- `Langlands.Global.cuspidalPairBoundaryNonvanishing` proves
  `Langlands.Global.CuspidalPairBoundaryNonvanishingStatement.{u, uQ}`, for
  number fields in every universe `u` and every factor universe `uQ`.
- `Langlands.Global.cuspidalPairBoundaryNonvanishingUniverseZero` proves
  `Langlands.Global.CuspidalPairBoundaryNonvanishingUniverseZeroStatement.{uQ}`,
  the instance at number fields in `Type`.

[Target statement](CuspidalPairBoundaryNonvanishingUniverseZeroStatement.md),
[universe-polymorphic statement](CuspidalPairBoundaryNonvanishingStatement.md).

For a number field with compact adelic quotient, take actual cuspidal
realizations `T`, `T'` of `GL_(r+1)`, `GL_(t+1)` with unitary central
characters and spectral presentations `P`, `P'`. For each finite set `S`
of finite places containing both exceptional sets, the theorem gives a
meromorphic function on `ℂ` represented on a right half-plane by the
absolutely convergent Euler product outside `S`. Every such function has
meromorphic order `≤ 0` at every point `1 + iy` with `y` real. This is the
boundary nonvanishing of Shahidi (1981), Theorem 5.2.

## Route

The proof uses the completed Rankin–Selberg L-function and a positivity
argument of de la Vallée Poussin type.

1. The completed Rankin–Selberg L-function of a pair trivial on the split
   centre is meromorphic with at most simple poles at `0` and `1`, which occur
   exactly for an equal-rank contragredient pair (Getz–Hahn, Theorem 11.7.1).
2. The Euler product converges absolutely for `Re s > 1` (Jacquet–Shalika,
   quoted by Getz–Hahn before Theorem 11.7.1).
3. The four-factor product of the two self-pairs and the two cross-pairs
   with opposite imaginary shifts has a nonnegative Dirichlet series. The
   Lean argument uses nonnegativity in the logarithmic Euler series to
   exclude positive order of the cross-pair factor on `Re s = 1`
   (Sarnak, §1, display (5)).

Sarnak records in the same place that the nonvanishing was first proved in
general by Shahidi with the Eisenstein-series method.

## Lean proof

`cuspidalPairBoundaryNonvanishing` fixes a number field `F : Type u` with
compact adelic quotient and composes four Library theorems.

1. `CuspidalPairPoles.cuspidalPairPole.{u, u}` proves
   `CuspidalPairPoleStatement`, the completed pole theorem over every number
   field, with real and complex places.
   `cuspidalPairPoleAt_of_statement` specializes it to `CuspidalPairPoleAt F`.
   [Completed pole theorem](CuspidalPairPoleProof.md)
2. `cuspidalPairAbsoluteConvergence.{u, u}` proves
   `CuspidalPairAbsoluteConvergenceStatement`: for unitary central characters
   and `Re s > 1` the logarithmic Euler series and the Euler product outside
   any admissible `S` converge absolutely, and the product is the exponential
   of the series.
   [Absolute convergence](CuspidalPairAbsoluteConvergence.md)
3. `CuspidalPairPartialContinuation.exists_partialPairL` turns 1 and 2 into
   `PartialPairContinuationAt F`: for unitary pairs trivial on the split
   centre, with presentations whose local components are irreducible and
   admissible, the partial product outside `S` has a meromorphic
   representative that equals the exponential of the logarithmic series on
   `Re s > 1`, is analytic away from `0` and `1`, has order `≥ -1` at `1`, and
   order `≥ 0` at `1` unless the pair is contragredient. The representative is
   the completed function multiplied by the entire denominators of the
   archimedean factors and of the finite factors at `S`.
   [Partial continuation](CuspidalPairPartialContinuation.md)
4. `cuspidalPairBoundaryNonvanishingAt_of_continuation` (module
   `Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingTCProof`) turns
   `PartialPairContinuationAt F` into `CuspidalPairBoundaryNonvanishingAt F`,
   which is by definition the body of the target statement at `F`.
   [Fieldwise boundary argument](CuspidalPairBoundaryNonvanishingTCProof.md)

Step 4 applies at an arbitrary number field with compact adelic quotient.

- **Normalization.** Twisting `T`, `T'` by the norm powers with exponents
  `-a`, `-b` makes both trivial on the split centre
  (`NormPowerTwist.exists_normPower_twist`). Unitarity of the central
  characters gives `Re a = Re b = 0`
  (`CuspidalPartialPairOrderOne.normalizer_re_eq_zero`). Auxiliary
  presentations with irreducible admissible components exist in the universe
  of the field (`cuspidalAllLocalIrreduciblePresentationExistence`), and `S`
  is enlarged to a finite set `S₀` containing the exceptional sets of their
  twists.
- **Boundary orders of the normalized pair.** For the normalized pair, the
  representative `M` of step 3 outside `S₀` is the exponential of the
  logarithmic series on each ray `σ + iθ`, `σ > 1`.
  `CuspidalPairLandauOrders.landauAsymptoticsReduction` computes the limit of
  the series divided by `log (1 / (σ - 1))` as `σ → 1⁺`: it is `1` at `θ = 0`
  for a contragredient pair and `0` otherwise. This is where the four-factor
  positivity argument enters. By
  `LogarithmicAsymptotics.tendsto_div_log_of_meromorphicOrderAt` the same
  limit is the negative of the order of `M` at `1 + iθ`, so that order is `-1`
  or `0`. [Landau argument](CuspidalPairLandauOrders.md)
- **Undoing the normalization.** At every place outside `S₀` the twists scale
  the two Satake spectra by `q_v^a`, `q_v^b`, so the Euler factor of the
  normalized pair at `s + a + b` is the original factor at `s`. Hence
  `s ↦ M (s + a + b)` represents the original partial product outside `S₀`,
  and since `a + b` is purely imaginary its order at `1 + iy` is the order of
  `M` at `1 + i(y + Im (a + b))`, which is `≤ 0`.
- **Returning to `S` and to every representative.**
  `CuspidalPairBoundaryNonvanishing.exists_isPartialPairLFunction_of_superset`
  multiplies by the finitely many factors at `S₀ ∖ S`, which gives the
  existence conjunct.
  `CuspidalPairBoundaryNonvanishing.meromorphicOrderAt_nonpos_of_superset`
  gives the nonvanishing conjunct for every representative outside `S`: each
  restored factor is the reciprocal of an entire function and has order `≤ 0`,
  and two representatives agree off a discrete set by the identity theorem.
  [Enlargement and uniqueness](CuspidalPairBoundaryNonvanishingReduction.md)

The auxiliary presentations in steps 1–3 live in the universe `u` of the
field. Step 4 compares their spectra at the places outside `S₀` with those of
the given presentations `P`, `P'` in the independent universe `uQ`.

`cuspidalPairBoundaryNonvanishingUniverseZero` is the instance
`cuspidalPairBoundaryNonvanishing.{0, uQ}` by the definitional equality of
`CuspidalPairBoundaryNonvanishingUniverseZeroStatement.{uQ}` with
`CuspidalPairBoundaryNonvanishingStatement.{0, uQ}`.

## Sources

"p." is the printed page and "PDF" the page of the registered file.

- F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), Theorem 5.2,
  p.353 (PDF 58) gives the boundary nonvanishing by applying Theorem 5.1,
  p.351 (PDF 56), through the Eisenstein-series method. Registered as
  `shahidi-1981-certain-l`, SHA-256
  `66e7148a9c31eaf9318e7936141ae6083587fbf15e3e239af244826572483ea4`.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*
  (2024), §11.7, p.309 (PDF 320) gives the norm-shift identity
  `L(s, π ⊗ |det|^(s₁) × π' ⊗ |det|^(s₂)) = L(s + s₁ + s₂, π × π')`, the
  reduction to representations trivial on the split centre, absolute
  convergence of the Euler product for `Re s > 1` (quoting Jacquet–Shalika,
  Theorem 5.3), and the meromorphic continuation in Theorem 11.7.1 with possible
  simple poles at `0`, `1` exactly for `m = n` and `π ≅ π'^∨`. Registered as
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
- P. Sarnak, *Nonvanishing of L-functions on Re(s) = 1* (2004), §1, display
  (5) and the lines after it, manuscript p.3 (PDF 3) give the product
  `L(s, π × π̃) L(s, π' × π̃') L(s + it₀, π × π') L(s − it₀, π̃ × π̃')` and the
  conclusion `L(1 + it₀, π × π') ≠ 0`, with the attribution of the general
  case to Shahidi. Registered as `sarnak-nonvanishing-line-one`, SHA-256
  `f1e1acb1af252fdf5c4dbad1e6bd2eeb7cbefb6eeff10f66dd5cb9ed4402d77d`.

The Markdown pages linked above record the sources of the four Library
theorems that the proof composes.
