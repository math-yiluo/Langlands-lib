# Holomorphy and nonvanishing of normalized intertwining operators in the convergent tempered range

## Statement

`TemperedStrictHolomorphyStatement` says the following. Let `π_1, …, π_m` be irreducible,
admissible and tempered smooth representations of the blocks of a block shape `B` of
`GL_N(F)`, let `σ ∈ S_m`, and let `s ∈ ℂ^m` with `Re(s_i - s_j) > 0` for every pair
`(i, j) ∈ inv(σ)` (the pairs `i < j` with `σ j < σ i`, the Library's
`permutationInversions`). Then `N(σ, π, ·)` is holomorphic at `s`
(`IsNormalizedHolomorphicAt`) and every value `A` of it at `s` (`IsNormalizedValue`) is a
nonzero intertwining map `I(π, s) → I(σπ, σs)`.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require; temperedness is the
Library's `IsTempered` of the canonical topological datum. The operators, their
presentations, holomorphy and values are those of the modules
`Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`. The statement is
`TemperedHolomorphyStatement` (module
`Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy`) with the strict
inequality `0 < Re(s_i - s_j)` in place of `0 ≤ Re(s_i - s_j)`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (2), printed p. 607: if every `π_i` is tempered and
  `Re(s_i - s_j) ≥ 0` for all `(i, j) ∈ inv(σ)`, then `N(σ, π, ·)` is holomorphic at `s` and
  `N(σ, π, s) ≠ 0`. In the proof, printed p. 608, MW take the case `Re(s_i - s_j) > 0` for
  all `i < j` from Borel–Wallach, p. 332, and derive the general case from it.
- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
  Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, Proposition IV.2.1, printed
  p. 284: for a tempered representation `π` of finite length of `M` and `χ` with
  `⟨Re χ, α̌⟩ > 0` for every `α ∈ Σ(P) ∩ Σ(P̄')`, the operator `J_{P'|P}(π ⊗ χ)` is given by
  convergent integrals. For the operator `M(σ, π, s)` the roots in `Σ(P) ∩ Σ(P̄')` are those
  between the blocks `i` and `j` of the pairs `(i, j) ∈ inv(σ)`, and for such a root
  `⟨Re χ, α̌⟩ = Re(s_i - s_j)`. The tensor product of the blocks `π_i` is an irreducible
  tempered representation of the Levi subgroup.
- H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464, §8: statement (6) in the proof of the Theorem of
  (8.2), printed p. 445, proved in (8.3), says that `L(s, π × σ)` has no pole in `Re(s) > 0`
  for square-integrable `π` and `σ`; the Proposition of (8.4), printed pp. 451–452, gives
  `L(s, π × σ) = ∏ L(s, π_i × σ_j)` for tempered `π` and `σ` induced from square-integrable
  `π_i` and `σ_j`, and in particular that `L(s, π × σ)` has no pole in `Re(s) > 0`. The
  contragredient of a tempered representation is tempered, so for `(i, j) ∈ inv(σ)` the
  factor `L(s_i - s_j, π_i × π̃_j)` has no pole at `s`, and `L(1 + s_i - s_j, π_i × π̃_j)`
  none either. Since local L-factors have no zeros and epsilon factors are units, the
  normalizing factor `r(σ, π, s) = ∏_{(i, j) ∈ inv(σ)} L(s_i - s_j, π_i × π̃_j)
  (L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))⁻¹` of MW, printed p. 607, has
  neither a zero nor a pole at `s`.

## Differences from the sources

- MW's (2) assumes `Re(s_i - s_j) ≥ 0` on `inv(σ)`. The statement here is the case of
  strict inequalities, the convergent range of the defining integrals.
- The case MW take from Borel–Wallach assumes `Re(s_i - s_j) > 0` for all `i < j`. Here the
  hypothesis is made only on the pairs of `inv(σ)`, which is the form in which Waldspurger's
  Proposition IV.2.1 gives convergence. This weaker hypothesis makes the statement stronger
  than that case, and it remains a special case of MW's (2).
- MW work over any local field; here `F` is a `p`-adic field.
- Waldspurger's Proposition IV.2.1 gives convergence of the unnormalized operator; the
  statement here concerns MW's normalized operator `N(σ, π, ·) = r(σ, π, ·)⁻¹ M(σ, π, ·)`,
  whose normalizing factor has neither a zero nor a pole at `s` by the result of JPSS above.

## Remarks

- This module states the property and does not prove it.
