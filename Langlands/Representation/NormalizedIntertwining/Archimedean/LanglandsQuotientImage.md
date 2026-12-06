# The Langlands quotient as the image of the longest archimedean normalized intertwining operator

## Statement

`LanglandsQuotientImageStatement` is the conjunction of
`LanglandsQuotientImageFor ℝ realParameterSystem` and
`LanglandsQuotientImageFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its
parameter system `S`, `LanglandsQuotientImageFor F S` says the following. Let `a ∈ Fˣ`, let
`δ_1, …, δ_r` be blocks of a block shape `B` of `N` that are irreducible admissible and
discrete series in the sense of MW §I.3 (`IsDiscreteSeriesBlock S (δ i) t` for some `t`:
a unitary character of `GL_1(F)` or, for `F = ℝ`, a discrete series of `GL_2(ℝ)`), and let
`s ∈ ℂ^r` with `Re(s_1) ≥ ⋯ ≥ Re(s_r)` (`Antitone`). Let `w = Fin.revPerm`, the longest
element of `S_r`. Then `N(w, δ, ·)` for the additive character `ψ_a` is holomorphic at `s`
(`IsNormalizedHolomorphicAt S a`), and for every value `A` of it at `s`
(`IsNormalizedValue S a`) the kernel of `A` is a `(𝔤, K)`-submodule of the `K`-finite
vectors of `I(δ, s)` (the Library's `IsGKSubmodule`), it is proper, and it contains every
proper `(𝔤, K)`-submodule. So the kernel is the unique maximal proper submodule: the image
of `A` is irreducible, and it is the only irreducible quotient of `I(δ, s)`, the Langlands
quotient `L(δ_1[s_1], …, δ_r[s_r])`.

The blocks, presentations, holomorphy and values, and the operators `N(σ, π, s)` are those
of the modules `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.2, property (1), printed p. 609: for unitary discrete series `δ_i` and
  `Re(s_1) ≥ ⋯ ≥ Re(s_r)`, the Langlands quotient `L(δ_1[s_1], …, δ_r[s_r])` is the unique
  irreducible quotient of `δ_1[s_1] × ⋯ × δ_r[s_r]` and its image under `N(w, δ, s)`. For
  strict inequalities MW refer to Borel–Wallach [B-W], p. 332, and they deduce the general
  case by the regrouping argument of §I.1: the indices are grouped into intervals of equal
  `Re(s_i)`, the blocks of each interval induce a tempered representation, and `N(w, δ, s)`
  factors into the longest operator for these tempered representations, with strictly
  decreasing exponents, and operators inside the intervals, which are isomorphisms by
  §I.1 (3).
- A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations
  of reductive groups*, Ann. of Math. Stud. 94, Princeton University Press (1980), p. 332,
  as cited by MW.

## Remarks

- MW's §I.2 treats archimedean and non-archimedean `F` alike; this module is the case
  `F = ℝ` and `F = ℂ`.
- The statement describes the image through the kernel, a submodule of `I(δ, s)`, so it
  applies to complex `s` and does not use the Library's Langlands data with real exponents.
- Values at a point of holomorphy do not depend on the presentation; the statement asserts
  the property for each of them.
- This module states the property and does not prove it.
