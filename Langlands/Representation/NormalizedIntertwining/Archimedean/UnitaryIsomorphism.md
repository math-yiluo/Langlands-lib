# Archimedean normalized intertwining operators on the unitary axis

## Statement

`UnitaryIsomorphismStatement` is the conjunction of
`UnitaryIsomorphismFor ℝ realParameterSystem` and
`UnitaryIsomorphismFor ℂ complexParameterSystem`. For `F = ℝ` or `ℂ` with its parameter
system `S`, `UnitaryIsomorphismFor F S` says the following. Let `a ∈ Fˣ`, let
`π_1, …, π_m` be blocks of a block shape `B` of `N` that are irreducible admissible and
unitarizable (`S.IsUnitarizable`: the Library's `IsRealUnitarizableGKModule` or
`IsComplexUnitarizableGKModule`, so the `(𝔤, K)`-module carries a positive definite
`K`-invariant Hermitian form for which every real direction of `𝔤𝔩_{N_i}(F)` is skew), let
`σ ∈ S_m` and let `s ∈ ℂ^m` with `Re(s_i - s_j) = 0` for every `(i, j) ∈ inv(σ)`. Then
`N(σ, π, ·)` for the additive character `ψ_a` is holomorphic at `s`, and every value of it
at `s` is a bijective map of `(𝔤, K)`-modules from the `K`-finite vectors of `I(π, s)` to
those of `I(σπ, σs)`, that is, an isomorphism of `(𝔤, K)`-modules.

The blocks, presentations, holomorphy and values, and the operators `M(σ, π, s)` and
`N(σ, π, s)` are those of the modules
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`,
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor` and
`Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (3), printed p. 607. The scan of p. 607 prints the hypothesis as
  `Re(s_j - s_j) = 0`; this is a misprint for `Re(s_i - s_j) = 0`, as the inversion
  condition of (2) and the use of (3) on p. 608 show. On printed p. 608 MW refer for the
  first assertion (holomorphy) to Shahidi [Sh 1], Theorem 3.1, Shahidi [Sh 2],
  Theorem 5.1 and Arthur [A, 2], Theorem 2.1, and derive the second from the
  irreducibility of inductions of unitary representations, Bernstein [B], 0.2, and
  Vogan [V, 3]. The bibliography of MW, printed p. 666, identifies these works as listed
  below.
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), 271–295 (MW's [Sh 1]), Theorem 3.1, printed pp. 288–289.
  This paper treats a non-archimedean field; its introduction, printed p. 271, says that
  for real groups the properties of Theorem 3.1 are verified by Arthur.
- F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
  GL(n)*, Amer. J. Math. 106 (1984), 67–111 (MW's [Sh 2]), Theorem 5.1, (5.2), printed
  p. 103: for irreducible admissible generic `π_1` of `GL_m(F)` and `π_2`, there is a
  normalization of the measures defining the local coefficient `C_χ` for which
  `C_χ(s, π_1 ⊗ π_2) = ω_2(-1)^m ε'(s, π_1 × π̃_2, ψ)`, where `ω_2` is the central character
  of `π_2` and `ε'` is the Rankin–Selberg functional-equation factor.
  This paper treats a non-archimedean field (introduction, printed p. 67).
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84 (MW's [A, 2]), Theorem 2.1, printed pp. 28–29, which covers
  archimedean fields (§3, printed pp. 32–38; complex groups by restriction of scalars,
  p. 32). Among its properties, (R2) is the composition law of the normalized operators
  and (R4) says that for unitary `π` the adjoint of `R_{P'|P}(π_λ)` is `R_{P|P'}(π_{-λ̄})`.
- J. N. Bernstein, *P-invariant distributions on GL(N) and the classification of unitary
  representations of GL(N) (non-archimedean case)*, Lecture Notes in Math. 1041 (1984)
  (MW's [B]), 0.2 and its corollary, printed pp. 50–51: for a non-archimedean field,
  normalized induction from an irreducible unitary representation of a Levi subgroup of
  `GL_N` is irreducible.
- D. A. Vogan, *The unitary dual of GL(n) over an archimedean field*, Invent. Math. 83
  (1986), 449–505 (MW's [V, 3]), as cited by MW for the archimedean case.

## Remarks

- The irreducibility theorems of Bernstein and Vogan give a sufficient condition for
  irreducibility of the full induction: `I(π, s)` is irreducible when all `Re(s_i)` are
  equal, the induction then being a twist of an induction from an irreducible unitary
  representation. MW's own uses of (3) need
  only the condition on `inv(σ)`. On p. 608 the elementary factors covered by (3) have
  equal real parts on their swapped pair only. In the regrouping on pp. 608–609 the real
  parts are constant on each interval and may drop strictly between intervals, while the
  reversal inside the intervals inverts only pairs within one interval. Under this
  condition the induced representations need not be irreducible: for two trivial blocks
  of `GL_1`, `σ = 1` and `s = (-1/2, 1/2)`, the hypothesis is vacuous and `I(π, s)` is the
  space of smooth functions on `P^1(F)`, whose `K`-finite vectors contain the constants as
  a proper invariant line.
- Bijectivity in the stated generality follows from (1) and holomorphy. If `(i, j) ∈ inv(σ⁻¹)`
  then `(σ⁻¹ j, σ⁻¹ i) ∈ inv(σ)`, and `(σs)_i - (σs)_j = s_{σ⁻¹ i} - s_{σ⁻¹ j}` has real
  part zero. So `σπ`, `σ⁻¹` and `σs` again satisfy the hypotheses, and `N(σ⁻¹, σπ, ·)` is
  holomorphic at `σs`. By (1), `N(σ⁻¹, σπ, σs) N(σ, π, s) = N(1, π, s)` and
  `N(σ, π, s) N(σ⁻¹, σπ, σs) = N(1, σπ, σs)`, and both are identities. The statement asserts
  only the conclusion.
- This module states the property and does not prove it.
