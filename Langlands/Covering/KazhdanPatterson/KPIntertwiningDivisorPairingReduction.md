# The pairing of intertwining integrals on a root divisor: reduction

The module `Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingReduction` proves

`kpIntertwiningDivisorPairingStatement_of_inputs :
  HeckeCompletedLFunctionPolesStatement → KPNormalizedIntertwiningCoefficientStatement →
  KPNormalizedCoefficientDivisorStatement → KPIntertwiningDivisorPairingStatement`

(all at the same universe `u`). So the pairing of the continued intertwining integrals of
Kazhdan and Patterson on the root divisors `ω_α^n = 1` follows from three statements: the poles of completed Hecke L-functions, the normalized intertwining coefficients
(Kazhdan and Patterson 1984, p. 112), and the relation of the normalized coefficients of `w` and
`w s_α` on the divisor. This theorem does not prove the target outright: it is conditional on the
three statements.

The cover-free part of the argument is `DivisorPairing.divisor_pairing_core` in the module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingAbstract`. Notation is as there:
`α = (i, j)` with `i < j`, `s = (i j)`, `N(u)` the inversions of `u`, `z_β(ν) = n(ν_p - ν_q)` for
`β = (p, q)`, and `N(y) = ‖y‖` the idelic norm.

## Auxiliary results (namespace `DivisorPairing`)

- `divisorStrip n l`: the strip `n((λ_m + Re ν_m) - (λ_k + Re ν_k)) < 1` for all `k < m`, i.e.
  `n⟨λ + Re ν, β⟩ > -1` for every positive root `β`. `isOpen_divisorStrip`: it is open (a finite
  intersection of open half-spaces).
- `residue_datum`: let `Λ`, `Λ'` be completed L-functions of a Hecke character `χ` and of `χ⁻¹`,
  and suppose `χ(y) N(y)^{z₀} = 1` for every idele `y`. Then there are `A`, `B` analytic at `0`
  with `B(0) = -A(0) ≠ 0` such that, for small `δ ≠ 0`, `Λ` is analytic at `1 + z₀ + δ`, `Λ'` at
  `1 - z₀ - δ`, and `δ Λ(1 + z₀ + δ) = A(δ)`, `δ Λ'(1 - z₀ - δ) = B(δ)`.

  Proof. Since `χ ‖·‖^{1+z₀} = ‖·‖` (`rootCharacter_one_add_eq_norm_iff`), the poles statement
  gives, through `exists_completedLFunction_local`, a function `C` analytic at `s₀ = 1 + z₀` with
  `C(s₀) ≠ 0` and `(s - s₀) Λ(s) = C(s)` near `s₀` wherever `Λ` is analytic. Put
  `A(δ) = C(s₀ + δ)` and `B(δ) = -C(s₀ - δ)`. The hypothesis says
  `χ(y) N(y)^{z₀} · χ(y) N(y)^{z₀} = 1`, so
  `HeckeCharacter.IsCompletedLFunction.inv_eq_of_onIdeles_mul_cpow_eq_one` gives
  `Λ'(1 - z₀ - δ) = Λ(1 + z₀ - δ)`, and then `δ Λ'(1 - z₀ - δ) = δ Λ(s₀ - δ) = -C(s₀ - δ) = B(δ)`.
  Analyticity at the shifted points holds for small `δ ≠ 0` because `Λ`, `Λ'` are meromorphic
  (`NormalizedConstantTerm.eventually_analyticAt_add_mul`). Informally, `Λ(s) = ξ(s - z₀)`
  and `Λ'(s) = ξ(s + z₀)` for the completed Dedekind zeta function `ξ`, and the residues of
  `ξ(1 + δ)` and `ξ(1 - δ)` at `δ = 0` are opposite.
- `twisted_mul`: if `χ_{ad} = χ_{ab} χ_{bd}` on ideles for `a < b < d`, then the twisted
  characters `η(a, b)(y) = χ_{ab}(y) N(y)^{n(x_a - x_b)}` (for a fixed `x ∈ ℂ^r`) satisfy
  `η(a, d) = η(a, b) η(b, d)`, since `n(x_a - x_d) = n(x_a - x_b) + n(x_b - x_d)`.

## The pairing for a cover given by cocycle data

`kpIntertwiningDivisorPairing_of_mem_inversions` proves the conclusion of
`KPIntertwiningDivisorPairingProperties` when `w j < w i` (that is, `α ∈ N(w)`), for a family of
root characters `χ a b` (`a < b`) that is multiplicative along chains, with completed L-functions
`Λ a b` of `χ a b` and `Λ' a b` of `(χ a b)⁻¹`. It applies `divisor_pairing_core`, whose
hypothesis `n ≠ 0` holds because the degree `n` of the cover is nonzero (`NeZero n`), with:

- `M_k = (ν ↦ M_k ν g)`, and `h₁`, `h₂` the normalized coefficients of `M₁` (for `w`) and `M₂`
  (for `w s`) at `g` given by `KPNormalizedIntertwiningCoefficientProperties`, holomorphic on
  `S = divisorStrip n l`;
- `H₁(ν) = ‖t‖^{wν}` and `H₂(ν) = ‖t‖^{wsν}` (`borelHeightCharacter`), continuous by
  `differentiable_borelHeightCharacter`; `D₁`, `D₂` open dense because `M₁`, `M₂` are
  meromorphic on them; the `Λ`, `Λ'` meromorphic and not identically zero near any point
  (`HeckeCharacter.IsCompletedLFunction.not_eventually_eq_zero`);
- the relation `H₁ h₁ = H₂ h₂` on `S ∩ {z_α = z₀}` from `KPNormalizedCoefficientDivisorProperties`
  (at such points `χ_α ‖·‖^{z_α(ν)} = χ_α ‖·‖^{z₀} = 1`);
- the residue datum from `residue_datum` with `z₀ = n(ν₁ᵢ - ν₁ⱼ)`;
- the ratio relations at a point `x` of the divisor: with `η` as in `twisted_mul`, `η(i, j) = 1`
  on the divisor, so `eta_swap` gives `η(s p, s q) = η(p, q)` for every positive root
  `(p, q) ≠ α` that `s` keeps positive. By
  `HeckeCharacter.IsCompletedLFunction.eq_of_onIdeles_mul_cpow` and
  `HeckeCharacter.IsCompletedLFunction.inv_eq_of_onIdeles_mul_cpow` this yields
  `Λ_{sβ}(1 + z_{sβ}(x)) = Λ_β(1 + z_β(x))` and `Λ'_{sβ}(1 - z_{sβ}(x)) = Λ'_β(1 - z_β(x))`.
  For `i < k < j`, `η(i, k) η(k, j) = η(i, j) = 1`, and
  `HeckeCharacter.IsCompletedLFunction.inv_eq_of_onIdeles_mul_cpow_eq_one` yields
  `Λ'_{ik}(1 - z_{ik}(x)) = Λ_{kj}(1 + z_{kj}(x))` and `Λ'_{kj}(1 - z_{kj}(x)) = Λ_{ik}(1 + z_{ik}(x))`.
  All these identities are asserted only where both sides are analytic, which is how
  `divisor_pairing_core` uses them.

`kpIntertwiningDivisorPairingProperties_of_inputs` derives `KPIntertwiningDivisorPairingProperties`
from the poles statement, `KPNormalizedIntertwiningCoefficientProperties`,
`KPNormalizedCoefficientDivisorProperties` and two hypotheses on the cover: every positive root has
a root character (`hRoot`), and root characters are multiplicative along chains `a < b < d`
(`hMul`). Given the root character `χ` of `α`, it chooses root characters for the other positive
roots, keeping `χ` at `α`, and completed L-functions of them and of their inverses
(`HeckeCharacter.exists_isCompletedLFunction`). If `w j < w i` the previous theorem applies. Otherwise
`w i < w j`, so `w' = w s` has `w' j < w' i` and `w' s = w` (`Equiv.mul_swap_mul_self`); the
previous theorem for `w'`, with the roles of `M₁` and `M₂` exchanged, gives the same identity with
the two terms in the other order.

## The statement for the Kazhdan–Patterson cover

`kpIntertwiningDivisorPairingStatement_of_inputs` specializes to the cover built from the Hilbert
symbol (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`) with its rational splitting. There
the two hypotheses on the cover hold:

- `hRoot`: `kpWeil_exists_isKPRootPowerHeckeCharacter` (every root character `ω_α^n` is a Hecke
  character);
- `hMul`: a root character is `ω` composed with the root-power elements
  (`IsKPRootPowerHeckeCharacter.onIdeles_eq`), and the root-power element of `(a, d)` is the
  product of those of `(a, b)` and `(b, d)` (`kpWeil_kpRootPowerLift_mul_root`).

## References

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  Section II.1, Theorem II.1.3 and its proof (pp. 111–113).
- J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions* (Corvallis 1977), Proc. Sympos. Pure Math. 33, Part 2, 1979, Section 3.
