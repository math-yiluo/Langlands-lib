# The Langlands quotient as the image of the longest normalized intertwining operator

## Statement

`LanglandsQuotientImageStatement` says the following. Let `δ_1, …, δ_r` be irreducible,
admissible, unitarizable and square-integrable
(`F.canonicalTopologicalData.IsSquareIntegrable`) representations of the blocks of `B`, and
`s ∈ ℂ^r` with `Re(s_1) ≥ ⋯ ≥ Re(s_r)` (`Antitone`). Let `w = Fin.revPerm`, the longest
element of `S_r`. Then `N(w, δ, ·)` is holomorphic at `s`, and for every value `A` of it at
`s` the image of `A`, a subrepresentation of `I(wδ, ws)`, is the irreducible head of
`I(δ, s)` in the sense of the Library's `Classification.IsIrreducibleHead`: an irreducible
quotient of `I(δ, s)` whose kernel is the kernel of every irreducible quotient. In
particular `I(δ, s)` has a unique irreducible quotient, and it is the image of `A`.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. The operators
`N(σ, π, s)`, their presentations, holomorphy and values are those of the modules
`Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.2, property (1), printed p. 609: if `Re(s_1) ≥ ⋯ ≥ Re(s_r)`, the Langlands
  quotient `L(δ_1[s_1], …, δ_r[s_r])` is the unique irreducible quotient of
  `δ_1[s_1] × ⋯ × δ_r[s_r]` and its image under `N(w, δ, s)`. MW refer to Borel–Wallach
  [B-W], p. 332, for strict inequalities, and deduce the general case by the regrouping
  argument of §I.1.
- A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations
  of reductive groups*, Ann. of Math. Stud. 94 (1980), p. 332, as cited by MW.

## Remarks

- The Library's Langlands data (`SquareIntegrableLanglandsDatum`, `IsLanglandsQuotient` in
  `Langlands.Representation.Classification.LanglandsData`) describe the same quotient
  through the twisted product induction with real exponents. The statement is phrased
  with `IsIrreducibleHead` so that it applies to complex `s`.
- This module states the property and does not prove it.
