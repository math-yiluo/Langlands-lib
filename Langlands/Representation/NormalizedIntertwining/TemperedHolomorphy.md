# Holomorphy and nonvanishing of normalized intertwining operators for tempered blocks

## Statement

`TemperedHolomorphyStatement` says the following. Let `π_1, …, π_m` be irreducible,
admissible and tempered (`F.canonicalTopologicalData.IsTempered`), `σ ∈ S_m` and
`s ∈ ℂ^m` with `Re(s_i - s_j) ≥ 0` for every `(i, j) ∈ inv(σ)` (the Library's
`permutationInversions`). Then `N(σ, π, ·)` is holomorphic at `s`
(`IsNormalizedHolomorphicAt`) and every value `A` of it at `s` (`IsNormalizedValue`) is a
nonzero intertwining map `I(π, s) → I(σπ, σs)`.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. The operators
`M(σ, π, s)` and `N(σ, π, s)`, their presentations, holomorphy and values are those of the
modules `Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (2), printed p. 607, with its proof on printed pp. 608–609. For
  `Re(s_i - s_j) > 0` for all `i < j` MW refer to Borel–Wallach [B-W], p. 332. In the
  general case, holomorphy follows by factoring `N(σ, π, ·)` into operators of simple
  reflections, each covered by (3) or by the strict case. For the nonvanishing MW compose
  with operators that are holomorphic by the part already proved and reduce to the
  longest element `w` of `S_m` at a parameter whose real parts are weakly decreasing,
  `Re(s_i - s_j) ≥ 0` for all `i < j`. They then group the indices into intervals on which
  `Re(s_i)` is constant, with strict decrease between consecutive intervals. Let `Π_k` be
  the tempered representation induced, in the original order, from the blocks
  `π_i ⊗ |det|^{i Im(s_i)}` of the `k`-th interval, `z_k` the common value of `Re(s_i)` on
  it, and `w''` the longest element of the permutations of the intervals. Let `b` be the
  permutation of `{1, …, m}` that reverses the order of the intervals and keeps the order
  inside each of them. Induction in stages gives `I(Π, z) = I(π, s)` and identifies
  `N(b, π, s)` with `N(w'', Π, z)`, which acts first:
  `N(w, π, s) = N(w b⁻¹, bπ, bs) N(b, π, s)`. The `z_k` decrease strictly, so
  `N(w'', Π, z) ≠ 0` by the strict case. The second factor reverses the order inside each
  interval of the permuted list; all pairs it inverts have equal real parts, so it is an
  isomorphism by (3) (the printed text on p. 609 refers to "(2)" at this point, but the
  isomorphism property is the conclusion of (3)). Hence `N(w, π, s) ≠ 0`.
- A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations
  of reductive groups*, Ann. of Math. Stud. 94, Princeton University Press (1980), p. 332,
  as cited by MW.

## Remarks

- Values at a point of holomorphy do not depend on the presentation; the statement asserts
  nonvanishing for each of them.
- This module states the property and does not prove it.
