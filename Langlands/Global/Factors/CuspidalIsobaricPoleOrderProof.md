# The pole order at `s = 1` of a cuspidal L-function against an isobaric sum

`Langlands.Global.cuspidalIsobaricPoleOrder` proves
`Langlands.Global.CuspidalIsobaricPoleOrderStatement.{u, uQ}`, Getz–Hahn
Lemma 11.8.1 for actual cuspidal realizations trivial on the split components
of their centres. It keeps all hypotheses of the statement and both universe
parameters: `u` for the number field and `uQ` for the factor universe of the
spectral presentations. The theorem gives three things. The finite pair data
and archimedean parameters of every pair `(π₀, π_i)` exist. For every choice
of them, each completed pair L-function `Λ(s, π₀ × π_i)` exists as a
meromorphic function on `ℂ`. For every such family `Λ`, the product
`∏ i, Λ i` has at `s = 1` a pole of order the number of `i` with
`π_i ≅ π₀^∨`, in the sense of `CuspidalIsobaricPoles.HasPoleOrder`.
[Target statement](CuspidalIsobaricPoleOrderStatement.md)

## Proof

The Lean proof is one application of two Library theorems:

```
cuspidalIsobaricPoleOrderLandauReduction CuspidalPairPoles.cuspidalPairPole
```

- `Langlands.Global.CuspidalPairPoles.cuspidalPairPole` proves
  `CuspidalPairPoleStatement.{u, uQ}`, Getz–Hahn Theorem 11.7.1 for these
  realizations. For each pair it gives the finite data, the archimedean
  parameters and a completed pair L-function. That function has at most simple
  poles at `0` and `1`. It has them exactly when the ranks agree and the
  realizations are contragredient, and it is bounded in vertical strips away
  from the two points.
  [Completed pair poles](CuspidalPairPoleProof.md)
- `Langlands.Global.cuspidalIsobaricPoleOrderLandauReduction` proves
  `CuspidalIsobaricPoleOrderLandauReductionStatement.{u, uQ}`: the pair-pole
  statement implies the target in the same universes. Applied to
  `cuspidalPairPole`, it gives the target.
  [Reduction](CuspidalIsobaricPoleOrderLandauReduction.md)

The reduction does the mathematical work beyond Theorem 11.7.1. It needs to
show that `Λ i` has no zero at `s = 1` when `π_i ≇ π₀^∨`. Such a zero would
lower the order of the pole of the product, and Getz and Hahn's one-line proof
("apply Theorem 11.7.1") does not exclude it. The reduction proceeds as
follows:

1. It obtains the existence conjuncts from the pair-pole theorem. A given
   `Λ i` and the function of the pair-pole theorem agree on a right
   half-plane, where both are the same Euler product, so by the identity
   theorem they have the same order at `1`. Hence `ord_1 Λ i ≥ -1`, with
   negative order exactly under the pole criterion of the pair theorem.
2. It identifies that criterion, "`T₀` realizes the contragredient of
   `T i`", with the condition counted by
   `CuspidalIsobaricPoles.contragredientMultiplicity`, "`T i` realizes the
   contragredient of `T₀`". The two are equivalent by
   `Langlands.Automorphic.CuspidalOperatorRealization.isContragredientOf_symm`.
3. It proves `ord_1 Λ i ≤ 0`. On a right half-plane `Λ i` is the partial
   pair L-function outside the exceptional finite places times the finitely
   many exceptional finite factors and the archimedean factors. Each of
   these factors is the reciprocal of an entire function that is not
   identically zero, so it has nonpositive order at `1`. The partial pair
   L-function has order exactly `-1` at `s = 1` in the contragredient case
   and `0` otherwise. That order comes from the absolute convergence of its
   Euler product (`cuspidalPairAbsoluteConvergence`) and from Landau's
   asymptotics of the logarithmic Euler series as `σ → 1⁺`
   (`CuspidalPairLandauOrders.landauAsymptoticsReduction`).
4. Each `Λ i` therefore has order `-1` at `1` for a counted index and `0`
   otherwise. The orders of the finitely many factors add
   (`meromorphicOrderAt_fun_prod`), so the product has order
   `-(contragredientMultiplicity T₀ T)`.

Shahidi's nonvanishing theorem on `Re s = 1`
(`CuspidalPairBoundaryNonvanishingStatement`) is not used.

## Provenance

The route is the one of Getz and Hahn: the isobaric pole formula follows
from the completed pair theorem and additivity of orders. The proof also
excludes a zero at `s = 1` of the non-contragredient factors. It does so
through Jacquet–Shalika's logarithmic comparison of the partial Euler
product, as cited in the reduction's page.

- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*
  (2024), registered as `getz-hahn-2024-automorphic-representations`,
  SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
  The Euler product is (11.23), printed p. 308 (PDF p. 319). Theorem 11.7.1 is
  on printed p. 309 (PDF p. 320). The isobaric conventions of §11.8 are on
  printed pp. 311–312 (PDF pp. 322–323), and Lemma 11.8.1 with its proof is on
  printed p. 312 (PDF p. 323).
- H. Jacquet and J. A. Shalika, *On Euler Products and the Classification of
  Automorphic Representations II* (1981), registered as
  `jacquet-shalika-1981-euler-ii`, Theorem 4.1 and its proof, printed
  pp. 805–806 (PDF pp. 30–31): the logarithmic comparison used in the
  reduction for the order of the partial L-function at `s = 1`.
