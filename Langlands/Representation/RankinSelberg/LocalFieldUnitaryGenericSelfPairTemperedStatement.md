# Unitary generic representations with a pole-free self-pair L-function are tempered

The module `Langlands.Representation.RankinSelberg.LocalFieldUnitaryGenericSelfPairTemperedStatement`
defines the proposition `RankinSelberg.LocalFieldUnitaryGenericSelfPairTemperedStatement.{u, uV}`.
The module states the result and does not prove it.

## Notation (Library)

- `K : Type u` is a nonarchimedean local field of characteristic zero given by instances
  (`IsNonarchimedeanLocalField K`, `CharZero K`), with residue cardinality `q`.
- `AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π σ P` says
  `L(s, π × σ) = 1 / P(q^{-s})`, for a nontrivial additive character `ψ` and an additive Haar
  measure `ν` (the polynomial does not depend on them). It is `False` when a rank is `0`.
- A pole of `L(s, π × σ)` with `Re s > 0` is a zero `z = q^{-s}` of `P` with `‖z‖ < 1`.
- `BaseChange.IsTemperedRep π` is temperedness modulo the center: for every Haar measure on the
  central quotient, `π` is admissible, has a unitary central character and matrix coefficients
  in `L^{2+ε}` modulo the center for every `ε > 0`.

## The statement

Let `π` be a representation of `GL_n(K)` on `V : Type uV` that is irreducible, admissible,
unitarizable (`IsUnitarizable π`) and generic: for some `r` with `r + 1 = n` and some nontrivial
additive character, `π`, viewed as a representation of `GL_{r+1}(K)`, has a Whittaker functional
(`Whittaker.IsGeneric`), in the same form as `CyclicInductionDiscreteSeriesLiftStatement` and
`Classification.LocalFieldUnitaryGenericExhaustionStatement`. If for some `ψ`, `ν` the
L-polynomial `P` of `π × π̌` (`π̌ = smoothContragredient π`) satisfies `P(z) ≠ 0` for all
`‖z‖ < 1`, then `π` is tempered.

## Mathematical justification

The statement is not taken from a single source; it is the standard combination of the
following facts.

1. **Generic representations are standard modules** (JPSS 1983, (9.4), printed p. 458, with the
   Langlands classification). An irreducible generic `π` is isomorphic to the full induced
   representation `ξ = Ind(π_1 ⊗ ⋯ ⊗ π_m)` with `π_i = π_{i,0} ⊗ |det|^{u_i}`, `π_{i,0}`
   tempered and `u_1 > ⋯ > u_m` real, and the display (3) there gives
   `L(s, π × π̌) = ∏_{i,j} L(s + u_i − u_j, π_{i,0} × π̌_{j,0})`.
2. **Symmetry from unitarity.** For unitarizable `π` the complex conjugate `π̄` is isomorphic to
   `π̌`. The Langlands data of `π̌` are `(π̌_{i,0}, −u_i)` and those of `π̄` are
   `(π̄_{i,0}, u_i) = (π̌_{i,0}, u_i)`, since the tempered `π_{i,0}` are unitary. Uniqueness of
   Langlands data gives `u_m = −u_1` and `π_{m,0} ≅ π_{1,0}`.
3. **The pole at `s = 0`.** A tempered `π_{1,0}` is a product of square-integrable
   representations `δ`, and `L(s, δ × δ̌)` has a pole at `s = 0` (JPSS 1983, Theorem (8.2),
   printed pp. 444–445), so `L(s, π_{1,0} × π̌_{1,0})` has a pole at `s = 0`.

If `π` is not tempered then `m ≥ 2`: for `m = 1` the unitary central character of `π` forces
`u_1 = 0` and `π ≅ π_{1,0}`. Hence `u_1 > u_m = −u_1`, so `u_1 > 0`. The factor `L(s − 2u_1, π_{1,0} × π̌_{1,0})` (`i = m`, `j = 1`) then has a pole at
`s = 2u_1 > 0`. All factors are reciprocals of polynomials in `q^{-s}`, so poles cannot cancel
and `L(s, π × π̌)` has a pole with `Re s > 0`, against the hypothesis.

Unitarity cannot be dropped: for unitary characters `η_1`, `η_2` of `K^×` with `η_1η_2^{-1}`
ramified, the irreducible generic representation `η_1|·|^{1/4} × η_2|·|^{-1/4}` of `GL_2(K)` has
`L(s, π × π̌) = ζ(s)^2 L(s + 1/2, η_1η_2^{-1}) L(s − 1/2, η_2η_1^{-1})`, where the last two
factors are `1`; it has no pole with `Re s > 0`, but `π` is not tempered. Genericity is used in step 1.

## Sources

- H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464. Source ID `jpss-1983-rankin-selberg`, SHA-256
  `d9feed6388ca5acf02ecc6a8cce984871a7c28f062ff441e45a71fa2d8962245`. Theorem (8.2), printed
  pp. 444–445; (9.4), printed p. 458.
- M. Tadić, *Classification of unitary representations in irreducible representations of
  general linear group (non-archimedean case)*, Ann. Sci. ENS (4) 19 (1986), 335–382.
  `tadic-1986-unitary`, SHA-256
  `08e4e1e7c1ccc1e340999287867bc0448f3d8f4bab49906fbf1deda866ae4683`. Theorem D, printed
  pp. 338–339, describes the generic unitary representations explicitly; the argument above
  does not need it.
