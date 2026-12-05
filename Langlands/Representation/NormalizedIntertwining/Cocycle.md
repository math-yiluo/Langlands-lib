# The cocycle relation of the normalized intertwining operators

## Statement

`NormalizedCocycleStatement` says the following. Let `π_1, …, π_m` be irreducible
admissible representations of the blocks of `B` and `σ, σ' ∈ S_m`. Let `P₁` present
`N(σ, π, ·)`, `Q` present `N(σ', σπ, ·)` (for the shape `σB` and the blocks `σπ`) and `P₃`
present `N(σ'σ, π, ·)`, all three in the sense of `IsNormalizedPresentation`. Then for every
`s ∈ ℂ^m`

`den₃(χ_s) • Q.num(σs) ∘ P₁.num(s) = (den₁(χ_s) den_Q(χ_{σs})) • P₃.num(s)`

as maps `I(π, s) → I(σ'σπ, σ'σs)`, where `den(χ_s)` is `RationalFamily.denAt`. Where the
three denominators do not vanish this is `N(σ', σπ, σs) ∘ N(σ, π, s) = N(σ'σ, π, s)`. The
target shapes `σ'(σB)` and `(σ'σ)B` are equal by definition, and so are the blocks and
parameters, so the two sides have the same type.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. The operators
`M(σ, π, s)` and `N(σ, π, s)`, their presentations, holomorphy and values are those of the
modules `Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (1), printed p. 607: for `σ, σ' ∈ S_m`,
  `N(σ', σπ, σs) N(σ, π, s) = N(σ'σ, π, s)`. MW refer on p. 608 to Shahidi [Sh 1],
  Theorem 3.1, to Shahidi [Sh 2], Theorem 5.1, and to Arthur [A, 2], Theorem 2.1; the
  bibliography of MW, printed p. 666, identifies these three works as listed below.
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), 271–295 (MW's [Sh 1]), Theorem 3.1(c), (3.4), printed
  pp. 288–289: the composition law of the normalized operators, with the second operator
  acting on the transported representation and parameter.
- F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
  GL(n)*, Amer. J. Math. 106 (1984), 67–111 (MW's [Sh 2]), Theorem 5.1, (5.2), printed
  p. 103: the local coefficient of a pair of generic representations is the
  Rankin–Selberg functional-equation factor of `π_1 × π̃_2`, up to a central-character sign.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84 (MW's [A, 2]), Theorem 2.1.

## Remarks

- MW's equality is one of meromorphic families. Both sides of the cleared identity are,
  on the compact chart, Laurent polynomials in the `q^{-s_i}` applied to fixed inputs. So
  agreement on the dense set where all denominators are nonzero is the same as agreement
  at every `s`, and the statement for all presentations is equivalent to MW's relation.
- With the Tits lifts of `weylRepresentative` the case `σ' = σ⁻¹` is compatible with the
  normalization by the factors for the fixed `ψ` (see the Markdown of the Basic module).
- This module states the relation and does not prove it.
