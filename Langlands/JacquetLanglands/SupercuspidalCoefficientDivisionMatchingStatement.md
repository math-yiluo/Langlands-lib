# Matching cutoff coefficients of a local supercuspidal Jacquet–Langlands pair (statement)

The module defines the proposition
`Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingStatement`. The proposition
is not proved in this module.

## Hypotheses

- `F` is a nonarchimedean local field of characteristic zero (`[ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]`).
- `D` is a central division algebra over `F` of finite dimension, with its module topology
  (`[DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]`), and `n > 0`. The relation between `n` and `D`
  is part of the hypothesis `IsJacquetLanglandsPair` below.
- `G = GL_n(F)` and `Dˣ` carry their Borel σ-algebras; `μ` is a Haar measure on `G` and `ν` a
  Haar measure on `Dˣ`.
- `π` is a complex representation of `G` on `V` and `τ` a complex representation of `Dˣ` on
  `W`, with `IsJacquetLanglandsPair F D n π τ` (the local Jacquet–Langlands relation of
  `Langlands/JacquetLanglands/Relation.lean`), `IsSquareIntegrable π` and
  `GeneralLinear.IsSupercuspidal π`.

## The two cutoff coefficients

For a vector `v ∈ V` and a smooth linear form `ℓ` on `V` (`ℓ : SmoothDual π`),
`BaseChange.SupercuspidalCutoff.cutoff π ℓ.val hn hπ ℓ.2 v` is the locally constant compactly
supported function

`g ↦ ℓ(π(g⁻¹) v)` if `0 ≤ ord(det g) < n`, and `0` otherwise,

on `G` (`cutoffFun`, with `detOrd` the normalized valuation of the determinant).

For `w ∈ W` and `k : SmoothDual τ`, `DivisionCutoff.cutoff F D τ _ w k` is the locally constant
compactly supported function

`x ↦ k(τ(x⁻¹) w)` if `0 ≤ DivisionCutoff.ord F D x < dim_F D`, and `0` otherwise,

on `Dˣ`, where `DivisionCutoff.ord F D` is the integer order used in
`Langlands/JacquetLanglands/DivisionCutoffCoefficient.lean` (the valuation of the determinant
of left multiplication); multiplication by a scalar uniformizer shifts it by `dim_F D`, as it
shifts `ord(det g)` by `n`. On corresponding elements the two windows agree (that module
proves the order relation).

## The statement

There is a complex number `a ≠ 0`, depending on `F`, `D`, `n`, `μ`, `ν`, `π`, `τ` only, such
that for all `v ∈ V`, `ℓ : SmoothDual π`, `w ∈ W`, `k : SmoothDual τ` with `ℓ(v) = k(w)`, the
functions

`f = cutoff π ℓ v` on `G` and `f' = a • cutoff τ w k` on `Dˣ`

satisfy

1. `HasVanishingConstantTerms f`: the integrals of all two-sided translates of `f` over the
   unipotent radicals of the proper standard block parabolic subgroups vanish;
2. `AreMatching μ ν f f'`: the orbital integrals of `f` vanish at the regular semisimple
   elements that are not elliptic, and at every pair of corresponding elements the orbital
   integrals of `f` and `f'` agree for associated measures on the centralizers
   (`Langlands/JacquetLanglands/DivisionMatching.lean`).

## Source and derivation

Deligne, Kazhdan and Vignéras, *Représentations des algèbres centrales simples p-adiques*
(1984), Introduction §g, printed pp. 36–37, express the orbital integrals over the quotient by
the centre of a coefficient `g ↦ ℓ(π(g⁻¹) v)` of a supercuspidal representation at a regular
elliptic element through the formal degree and the value of the character at the inverse
element; on `Dˣ`, compact modulo its centre, the same holds for every irreducible
representation, the formal degree for the probability measure of the central quotient being
the dimension. The characters of a Jacquet–Langlands pair agree up to the sign `(−1)^{n−1}` at
corresponding elements. Hence coefficients with the same value at the identity have
proportional orbital integrals, the factor depending only on the measures, the formal degree,
the dimension and the sign: this is the scalar `a`. The cutoffs select one period of the
determinant, respectively of the reduced norm, modulo the scalar uniformizer, which converts
the integrals over the central quotients into the orbital integrals of compactly supported
functions; corresponding elements have the same characteristic polynomial, so they lie in the
windows simultaneously. The matching convention (associated measures on the centralizers) is
that of DKV §B.2.a, printed p. 83. The vanishing of the constant terms of the cutoff
supercuspidal coefficient gives the vanishing of its orbital integrals at regular
non-elliptic elements.
