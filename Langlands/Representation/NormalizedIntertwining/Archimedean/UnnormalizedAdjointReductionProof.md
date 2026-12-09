# Proof of the reduction of the archimedean unnormalized adjoint identity

`unnormalizedAdjointReduction` proves `UnnormalizedAdjointReductionStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedAdjointReduction`):
`BlockMatrixCoefficientStatement → UnnormalizedAdjointStatement`.

## Structure of the proof

`unnormalizedAdjointFor_of F κ hBMC hRE hMI` proves `UnnormalizedAdjointFor F` for an `RCLike`
field `F` with its Borel σ-algebra, from a smooth Iwasawa factor `κ n` for every `n`, the matrix
coefficients `BlockMatrixCoefficientFor F`, the exchange `RadicalExchangeFor F` and the
majorant integrability `IntertwiningMajorantIntegrabilityFor F`. `unnormalizedAdjointReduction`
applies it to `ℝ` and `ℂ` with `LeviTensor.realCompactFactor` and
`LeviTensor.complexCompactFactor` (module `LeviIwasawa`), `radicalExchange` (module
`RadicalExchangeProof`) and `intertwiningMajorantIntegrability` (module
`IntertwiningMajorantIntegrabilityProof`).

In `unnormalizedAdjointFor_of`, the constant `c` of the statement is the constant of
`IntertwiningMajorantIntegrabilityFor` for `B`, `σ` and `c₀ = 0`. Write `w` for the Weyl
representative of `(B, σ)`, `w'` for that of `(σB, σ⁻¹)` and `t = w' w ∈ K`. Fix `s` in the
cone, intertwining integrals `A` and `A'`, `f ∈ I(π, s)` and `g ∈ I(σπ, −σs̄)`, and assume, as
in the statement, that for every `k ∈ K` the slices at `k` of `f`, `g`, `A f` and `A' g` lie
in the tensor products of `K`-finite functions:

1. The block measures are Haar measures on the compact groups `K_{n_i}`; the bridge gives, for
   every block, orbit data representing the form (i), the symmetry (ii) and the bound (iii).
2. The values of `f` on `K` are expanded as `∑_a f(x_a k) (E a).toFun` with tensor data `E a`
   (`exists_slice_expansion_mem`, `exists_tensorDatum`), and those of `g`, pulled back to the
   Levi of `B`, as `∑_b g(x'_b k) (E' b).toFun`.
3. `Ψ = coefficientFunction (κ N) σ s (σ(−s̄)) x E f g` is continuous
   (`continuous_coefficientFunction`), invariant under the common radical
   (`coefficientFunction_common_mul`), covariant with `commonRadicalModulus`
   (`coefficientFunction_levi_mul`), and `(k, x) ↦ Ψ(w⁻¹ n(x) w k)` is integrable
   (`exists_norm_coefficientFunction_le`, `integrable_forward_of_le`, with the majorant
   `leviMajorant` whose intertwining integrals converge by the choice of `c`).
4. `pairing_forward` writes the left integrand of the statement at `k ∈ K`,
   `H(g(k), (A f)(k))` on the Levi of `σB`, as `∫_x Ψ(w⁻¹ n(x) k)`, where `n(x)` runs over the
   inversion radical of `(B, σ)`; it uses the memberships of the slices of `g` and `A f` at
   `k`. `pairing_reverse` writes the right integrand, `H₀((A' g)(k), f(t k))` on the Levi of
   `B`, with `f(t k)` kept inside the pairing, as `∫_y Ψ(t⁻¹ n'(y) k)`, where `n'(y)` runs over
   the inversion radical of `(σB, σ⁻¹)`; it uses the memberships of the slices of `A' g` at
   `k` and of `f` at `t k`.
5. Left translation by `w ∈ K` in the outer integral over `K` (`integral_mul_left_eq_self`)
   turns the integral over `K` of the first form into the left side of `RadicalExchangeFor`,
   `∫_K ∫_x Ψ(w⁻¹ n(x) w k)`. Its right side is `∫_K ∫_y Ψ(t⁻¹ n'(y) t k)`, and left translation
   by `t ∈ K` turns it into the integral over `K` of the second form. So the two sides of the
   statement are equal.

## Supporting modules

Each has its own page; all are in `Langlands/Representation/NormalizedIntertwining/Archimedean/`.

- `LeviOrbitFunctional`: Levi orbit functionals and tensor data; the coefficient pairing.
- `CoefficientFunction`: pull-back from the Levi of `σB`, slices through the smooth Iwasawa
  factor, the coefficient function `Ψ`.
- `AdjointCharacters`: the scaling factors and inducing characters as products of powers of
  `blockNorm B m i = ‖det m_i‖^{dim_ℝ F}`; the character identities.
- `SliceIntertwining`: the slices of the intertwining integrals as integrals of slices.
- `OrbitFubini`: Fubini for orbit functionals and the joint integrability over the compact Levi
  and the inversion radical.
- `CoefficientProperties`: invariance, covariance and evaluations of `Ψ`.
- `CoefficientIntegrals`: the two sides at a point of `K` as integrals of `Ψ`.
- `CoefficientContinuity`: continuity of `Ψ`.
- `CoefficientBounds`: the majorant of `Ψ` at the forward points.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  §I.1 (4), printed pp. 607–608: the adjoint property of the normalized intertwining operators,
  with `N = r⁻¹ M`; the paper calls it immediate and gives no proof there. The coefficient
  function `Ψ`, its construction from the orbit data of the bridge, the Fubini arguments and the
  use of the radical exchange are those of the Lean development described above, not of that
  paper.
