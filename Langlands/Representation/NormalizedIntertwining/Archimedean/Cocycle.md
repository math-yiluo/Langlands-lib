# The cocycle relation of the archimedean normalized intertwining operators

## Statement

`NormalizedCocycleStatement` is the conjunction of
`NormalizedCocycleFor ℝ realParameterSystem` and
`NormalizedCocycleFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its parameter
system `S`, `NormalizedCocycleFor F S` says the following. Let `a ∈ Fˣ`, let `π_1, …, π_m`
be irreducible admissible blocks of a block shape `B` of `N`, and let `σ, σ' ∈ S_m`. Let
`P₁` present `N(σ, π, ·)`, `Q` present `N(σ', σπ, ·)` (for the shape `σB` and the blocks
`σπ`) and `P₃` present `N(σ'σ, π, ·)`, all three in the sense of
`IsNormalizedPresentation S a`, that is, for the additive character `ψ_a`. Then for every
`s ∈ ℂ^m`

`den₃(s) • Q.num(σs) ∘ P₁.num(s) = (den₁(s) den_Q(σs)) • P₃.num(s)`

as linear maps from the `K`-finite vectors of `I(π, s)` to those of `I(σ'σπ, σ'σs)`. Where
the three denominators do not vanish this is
`N(σ', σπ, σs) ∘ N(σ, π, s) = N(σ'σ, π, s)`. The target shapes `σ'(σB)` and `(σ'σ)B` are
equal by definition, and so are the blocks and the parameters, so the two sides have the
same type.

Here `ψ_a` is the Library's `realScaledCharacter a` (`x ↦ ψ_ℝ(a x)`) for `F = ℝ` and
`complexScaledCharacter a` (`z ↦ ψ_ℝ(Tr(a z))`) for `F = ℂ`, with `ψ_ℝ` the Library's
standard character of `ℝ`; every nontrivial unitary character of `F` is some `ψ_a`. The blocks, presentations and the
operators `M(σ, π, s)` and `N(σ, π, s)` are those of the modules
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (1), printed p. 607: for `σ, σ' ∈ S_m`,
  `N(σ', σπ, σs) N(σ, π, s) = N(σ'σ, π, s)`. MW treat archimedean and non-archimedean `F`
  together; for archimedean `F` the factors `L` and `ε` in `r(σ, π, s)` are those of the
  Langlands parameters, with a reference to Shahidi [Sh 3] (p. 607). For (1) MW refer on
  printed p. 608 to Shahidi [Sh 1], Theorem 3.1, to Shahidi [Sh 2], Theorem 5.1, and to
  Arthur [A, 2], Theorem 2.1; the bibliography of MW, printed p. 666, identifies these
  works as listed below.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84 (MW's [A, 2]), Theorem 2.1, property (R2), printed p. 28:
  `R_{P''|P}(π_λ) = R_{P''|P'}(π_λ) R_{P'|P}(π_λ)` for the normalized operators
  `R = r⁻¹ J`, as meromorphic functions of `λ`. For archimedean fields §3, printed pp. 32–38,
  proves the theorem with Langlands' normalizing factors (3.2), formed from the
  `L`-functions of the Langlands parameter; it takes the field to be `ℝ`, complex groups
  being covered by restriction of scalars (p. 32).
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), 271–295 (MW's [Sh 1]), Theorem 3.1. This paper treats a
  non-archimedean field; its introduction, printed p. 271, says that for real groups the
  properties of Theorem 3.1 are verified by Arthur.
- F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
  GL(n)*, Amer. J. Math. 106 (1984), 67–111 (MW's [Sh 2]), Theorem 5.1, printed p. 103.
  This paper treats a non-archimedean field (introduction, printed p. 67).
- F. Shahidi, *Local coefficients as Artin factors for real groups*, Duke Math. J. 52
  (1985), 973–1007 (MW's [Sh 3]), the archimedean counterpart of [Sh 2] for the
  normalizing factors.

## Remarks

- MW's equality is one of meromorphic families. On the compact chart, the numerators of
  presentations are entire in `s` at every input and every point, and a `K`-equivariant
  numerator keeps each `K`-isotypic subspace of the compact chart, which is finite
  dimensional for admissible blocks. So both sides of the cleared identity are entire in
  `s` on each `K`-finite input. Agreement on the dense set where all denominators are
  nonzero is therefore the same as agreement at every `s`, and the statement for all
  presentations is equivalent to MW's relation.
- Arthur's normalizing factors for real groups and MW's `r(σ, π, s)` are both built from
  archimedean `L`-factors of the Langlands parameters; MW's also contain the `ε`-factors
  for `ψ`. This module does not compare the two normalizations.
- This module states the relation and does not prove it.
