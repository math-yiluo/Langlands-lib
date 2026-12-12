# The reducibility exponent of a cuspidal lift

`KPCuspidalLiftExponentStatement` states Proposition 3.14 (3) of Zou, *Local metaplectic
correspondence and applications*, for the Kazhdan–Patterson covers of `GL_{r₀}(F)`, together
with the relation `MC(ρ̃ ν^t) ≃ MC(ρ̃) ν^(n t)` that its proof uses. Let `ρ̃` be a genuine
irreducible quasicuspidal representation of the cover that lifts to `L(Δ₀)` for a segment `Δ₀`
of length `m₀`. Then the reducibility exponent of `ρ̃` is `m₀ / n`, and the twist `ρ̃ ν^t` lifts
to `L(ν^(n t) Δ₀)`.

"Lifts to" is `IsKPCharacterLift`, Zou's character relation (3.2), defined in the module
`Langlands.Covering.KazhdanPatterson.KPCharacterLift`.

This file states the result and does not prove it.

## The data

- `F`, `n`, `hζ`, `hn`, `hA`, `H`, `c`, `hc`, `ψ`, `K`, `G`, `D` and `ε` are the binders of
  `KPSegmentHeadCorrespondenceStatement`: `G s` is the Kazhdan–Patterson cover of `GL_s(F)` with
  twist `c`, for every rank `s`, over a nonarchimedean local field `F : Type` of characteristic
  zero containing `n` distinct `n`-th roots of unity.
- `T = LocalFieldData.ofInstances F`; segments of `GL` are `Segment T` of the module
  `Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts`.
- `ρt` is a genuine representation of `G r₀`, `r₀ > 0`, that is irreducible and quasicuspidal
  (`IsKPQuasicuspidal`: for every proper standard parabolic subgroup, the coinvariants of the
  lifted unipotent radical vanish). This is Zou's `Cusp_ε(G̃_{r₀})`.
- `Δ₀` is a segment of degree `r₀` (through `h : r₀ = Δ₀.degree`), and `π₀` is an `L(Δ₀)`
  (`IsSegmentHead T Δ₀ π₀`) whose central character `ω₀` is trivial on `μ_n(F)`.
- `ρt` lifts to `π₀`, transported to `GL_{r₀}(F)` by `GeneralLinear.reindex (finCongr h)`.

## The assertion

1. Every real `x` with `IsKPReducibilityExponent hn hA K H c D ε hr₀ ρt x` equals
   `Δ₀.length / n`. The predicate `IsKPReducibilityExponent` (Kaplan, Lapid and Zou,
   Proposition 6.10 (2)) says that `x > 0` and that, for every real `y`, every character `ω̃` of
   the centre of the cover of `GL_{2r₀}(F)` and every metaplectic tensor product `τ` of `ρ̃` and
   `ρ̃ν^y` for `ω̃`, the normalized induction of `τ` is reducible exactly when `y = ± x`. Zou
   writes `s(ρ̃)` for this exponent.
2. For every real `t` and every `π` with `IsSegmentHead T (Δ₀.twist (n t)) π`, the twist
   `ρ̃ ν^t = kpRealPowerTwist … t ρt` lifts to `π`.

The twist `ν^t` on the cover is `|det ∘ p|^t`, with `p` the projection to `GL_{r₀}(F)` and the
normalized absolute value of `F` (`JacquetLanglands.determinantNorm`). The twist of the segment,
`Segment.twist`, twists its base by the same character of `GL_R(F)`.

## Mathematical origin

Part 1 is Zou's Proposition 3.14 (3). Zou's statement fixes the cuspidal support
`{ρν^a, …, ρν^b}` of `MC(ρ̃)` with `m = b - a + 1`. Here `MC(ρ̃)` is `L(Δ₀)`, whose cuspidal
support is the set of members of `Δ₀`, so `m = Δ₀.length`. Zou's proof applies Casselman's
criterion to `(ρ̃ × ρ̃ν^(s(ρ̃)))_ω̃`, Proposition 3.10 (2) and Proposition 3.4 to the Jacquet
module of its essentially square-integrable subquotient, and Zelevinsky's §9 to the resulting
cuspidal support, which must be a segment.

Part 2 is the relation `MC(ρ̃ν^(s(ρ̃))) ≃ MC(ρ̃) ν^(n s(ρ̃))` used in that proof, for an
arbitrary real exponent. The star map sends `x` to an element `x*` over `xⁿ`, so the character
of `ρ̃ν^t` at `x*` is `|det x|^(n t)` times that of `ρ̃`, and every `t'` with `t'ⁿ = xⁿ` has
`|det t'| = |det x|`. Hence (3.2) for `(ρ̃, π₀)` gives (3.2) for `(ρ̃ν^t, π₀ ν^(n t))`, and
`π₀ ν^(n t)` is an `L(ν^(n t) Δ₀)`.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`.
  "Page 16 of 33": Proposition 3.14 and the start of the proof of (3). "Page 17 of 33": the end
  of the proof, with `MC(ρ̃ν^(s(ρ̃))) ≃ MC(ρ̃)ν^(ns(ρ̃))`.
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980), 165–210. Source
  `zelevinsky-1980-induced-ii`, §9.
