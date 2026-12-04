# Existence of rational presentations of the unnormalized intertwining operators

## Statement

`UnnormalizedPresentationExistence` says the following. Let `B` be a block shape of `N` and
`π_1, …, π_m` irreducible admissible representations of the blocks `GL_{N_i}(F)`. Then for
every `σ ∈ S_m` there is a rational family `P` (`RationalFamily`) with
`IsSelfDualUnnormalizedPresentation F ψ ν σ π P`. Concretely, `P` has a regular-function
denominator in the `q^{-s_i}`, a polynomial compact-chart numerator and actual numerators
`I(π, s) → I(σπ, σs)`, and there is a real `c` such that, at every `s` with
`Re(s_i - s_j) > c` for all `(i, j) ∈ inv(σ)`, `P` is regular and its value is the standard
intertwining integral `M(σ, π, s)` for the self-dual measure, in the sense of the Library's
`StandardIntertwining.HasIntegral`.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. The operators
`M(σ, π, s)` and `N(σ, π, s)`, their presentations, holomorphy and values are those of the
modules `Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
  Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), §IV.1, Théorème IV.1.1, printed
  pp. 276–278. For a representation of finite length of a Levi subgroup, the standard
  intertwining integral converges in a cone of twists and, in the compact picture, is
  rational in the twist, with one denominator for the whole operator.
- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607, where `M(σ, π, s)` is introduced as an operator depending
  meromorphically on `s ∈ ℂ^m`.

## Remarks

- The irreducible admissible blocks give a tensor product of finite length on the Levi.
  The cone of Waldspurger's theorem is given by the roots of `U_B` that are not roots of
  `U' = w_σ⁻¹ U_{σB} w_σ`. Between blocks `i < j` these are the pairs in `inv(σ)`, so the
  cone is `Re(s_i - s_j) > c` on `inv(σ)`. The identification of the Levi-twisted model of
  the Library's integral with `I(π, s)` is the theorem `leviInflatedInducing_eq` of the
  Basic module.
- A family indexed by unramified characters gives one indexed by `s` through
  `s ↦ χ_s`, so a presentation on the compact chart in the sense of
  `IsPolynomialOperatorOn` is what the theorem supplies.
- This module states the existence and does not prove it.
