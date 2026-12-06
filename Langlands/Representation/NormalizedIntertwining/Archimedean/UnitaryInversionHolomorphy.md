# Holomorphy of archimedean normalized intertwining operators at unitary inversion differences

## Statement

`UnitaryInversionHolomorphyStatement` is the conjunction of
`UnitaryInversionHolomorphyFor ℝ realParameterSystem` and
`UnitaryInversionHolomorphyFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its
parameter system `S`, `UnitaryInversionHolomorphyFor F S` says the following. Let `a ∈ Fˣ`,
let `π_1, …, π_m` be blocks of a block shape `B` of `N` that are irreducible admissible and
unitarizable (`IsIrreducibleAdmissible`, `S.IsUnitarizable`: the Library's
`IsRealUnitarizableGKModule` or `IsComplexUnitarizableGKModule` of the block's
`(𝔤, K)`-module), let `σ ∈ S_m` and let `s ∈ ℂ^m` with `Re(s_i - s_j) = 0` for every
`(i, j) ∈ inv(σ)` (`permutationInversions`, the pairs `i < j` with `σ i > σ j`). Then the
normalized operator `N(σ, π, ·)` for the additive character `ψ_a` is holomorphic at `s`
(`IsNormalizedHolomorphicAt S a σ π s`): some normalized presentation of it has a
denominator that does not vanish at `s`.

This is the first assertion of Mœglin–Waldspurger's property (3) of §I.1 for `GL_N(ℝ)` and
`GL_N(ℂ)`; `UnitaryIsomorphismStatement` of the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphism` is the whole
of (3), holomorphy together with bijectivity of the values. The blocks, presentations and
holomorphy, and the operators `N(σ, π, s)`, are those of the modules
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (3), printed p. 607 (the scan prints the hypothesis as
  `Re(s_j - s_j) = 0`, a misprint for `Re(s_i - s_j) = 0`). On printed p. 608 MW write
  "Cf. ([Sh1] th 3.1, [Sh2] th 5.1, [A,2] th 2.1) pour (1) et la première assertion de
  (3)": for the cocycle relation (1) and for the holomorphy asserted in (3) they refer to the
  works below.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84 (MW's [A, 2]), Theorem 2.1, printed pp. 28–29, with the archimedean case
  in §3, printed pp. 32–38. The theorem gives normalized operators `R_{P'|P}(π_λ)`,
  meromorphic in `λ`, with properties (R1)–(R8). By (R2) with `P'' = P`,
  `R_{P|P'}(π_λ) R_{P'|P}(π_λ) = 1`, and by (R4), for unitary `π`,
  `R_{P'|P}(π_λ)* = R_{P|P'}(π_{-λ̄})`; for imaginary `λ`, `-λ̄ = λ`, so the normalized
  operators of a unitary `π` are unitary wherever they are defined on the imaginary axis.
  By (R6) they are rational in the values `λ(α^∨)` for archimedean `F`.
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), 271–295 (MW's [Sh 1]), Theorem 3.1, printed pp. 288–289, for a
  non-archimedean field; its introduction, printed p. 271, says that for real groups the
  properties of Theorem 3.1 are verified by Arthur.
- F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
  GL(n)*, Amer. J. Math. 106 (1984), 67–111 (MW's [Sh 2]), Theorem 5.1, printed p. 103, for
  a non-archimedean field.

## Remarks

- The hypothesis concerns only the pairs inverted by `σ`; the other differences `s_i - s_j`
  are arbitrary. In MW's uses of (3) on printed pp. 608–609 the operators covered by (3)
  have imaginary differences on the pairs they invert only.
- Arthur's operators are normalized by his factors `r_{P'|P}(π_λ)`; the operators
  `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)` of the Library are normalized by MW's factor
  `r(σ, π, s)`, a product over `inv(σ)` of quotients of Rankin–Selberg `L`- and `ε`-factors
  (module `Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor`).
- This module states the property and does not prove it.
