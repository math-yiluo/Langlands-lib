# The inverse Jacquet–Langlands transfer from the two-place identity

`unitaryDivisionTransferExistence_of_auxiliarySign` derives
`UnitaryDivisionTransferExistenceStatement` from the two-place identity and
elliptic norms, given the sign comparison at the second place. The theorem
`unitaryDivisionTransferExistence_of_inputs` obtains that comparison by
elliptic trace separation. Its premises are listed here.

| premise | statement | universes |
| --- | --- | --- |
| `hG` | `DivisionTwoPlaceIdentityStatement` | `u, uV, uW` |
| `hO₁` | `EllipticNormTransferStatement` | `u, uV, uW` |
| `hO₂` | `EllipticNormTransferStatement` | `0, 0, 0` |
| `hS` | `SteinbergEllipticCharacterStatement` | `0, 0` |
| `hsep` | `Langlands.BaseChange.EllipticDiscreteTraceSeparationStatement` | `0, 0, 0, 0` |
| `hC` | `RegularEllipticCorrespondenceStatement` | `0` |
| `hFD₁` | `IrreducibleDivisionUnitsFiniteDimensionalStatement` | `u, uW` |
| `hFD₂` | `IrreducibleDivisionUnitsFiniteDimensionalStatement` | `0, 0` |

The conclusion is at the free universes `u, uV, uW` of the target. The premises
at universe `0` are used at the second field `F₂ : Type` supplied by `hG`.

This is the argument of Deligne–Kazhdan–Vignéras §B.1.f (one term with
multiplicity one) and §B.1.h (the sign `(-1)^(n-1)`), applied to the output of
the global comparison.

## Helper declarations

- `characterValueOrZero ρ hρ g`: the character value of `ρ` at `g` when one
  exists (`HasCharacterValue`), and `0` otherwise; `characterValueOrZero_eq`:
  it equals any character value at `g` (values are unique).
- `hasCharacterValue_one_of_equiv_trivial`: a representation equivalent to
  the trivial representation on `ℂ` has character value `1` everywhere.
- `sum_two_level_eq_single`: a two-level sum `∑ q, χ q * ∑ k, m q k * ψ q k`
  whose index set has the single element `⟨q₀, k₀⟩`, with `m q₀ k₀ = 1`,
  equals `χ q₀ * ψ q₀ k₀`.

## Proof of the reduction

Let `F`, `D`, `n`, `B` satisfy the hypotheses of the target.

1. *The two-place identity.* `hG` gives `F₂`, `D₂`, square-integrable
   irreducible `π₁` of `GL_n(F)` and `π₂` of `GL_n(F₂)`, the families `τ q` of
   `Dˣ` and `σ q k` of `D₂ˣ`, multiplicities `m q k ≥ 1`, and `(q₀, k₀)` with
   `τ q₀ ≃ B` and `σ q₀ k₀` trivial. By `hFD₁` and `hFD₂` all `τ q` and
   `σ q k` are finite-dimensional, so their character values are the traces
   `χ q x' = trace τ_q(x')` and `ψ q k y' = trace σ_{q,k}(y')`
   (`hasCharacterValue_trace`). With `A`, `B'` the chosen character values of
   `π₁`, `π₂` (`characterValueOrZero`), the identity reads
   `A x * B' y = ∑ q, χ q x' * ∑ k, m q k * ψ q k y'` for all corresponding
   pairs `x ↔ x'`, `y ↔ y'`. Since `Dˣ` and `D₂ˣ` have regular elements
   (`exists_isRegular`), each with a partner (`exists_corresponds_of_finrank`),
   `π₁` has a character value at every `x` with a partner, and likewise `π₂`.
2. *One term* (§B.1.f). `sum_sq_multiplicity_eq_one`
   (`Langlands.JacquetLanglands.TransferInputs.MultiplicityOne`) applies with
   `R₁ = Corresponds F D`, `R₂ = Corresponds F₂ D₂`: its independence
   hypotheses are `coeff_eq_zero_of_traceSum_corresponds`
   (`Langlands.JacquetLanglands.DivisionTraceIndependence`) for the families
   `τ` and `σ q`, and its norm hypotheses are `hO₁` at `(F, D, π₁, τ)` and
   `hO₂` at `(F₂, D₂, π₂, σ q)`. Hence `∑ q, ∑ k, m q k ^ 2 = 1`, and
   `eq_single_of_sum_sq_multiplicity_eq_one` shows that `⟨q₀, k₀⟩` is the only
   index, with `m q₀ k₀ = 1`. As `σ q₀ k₀` is trivial, `ψ q₀ k₀ = 1`, and the
   identity becomes `A x * B' y = χ q₀ x'` for all corresponding pairs.
3. *The second place is constant.* The independence lemma for the single
   representation `τ q₀` gives `x₀ ↔ x₀'` with `χ q₀ x₀' ≠ 0`; then `A x₀ ≠ 0`
   and `B' y = β := χ q₀ x₀' / A x₀` for every `y` with a partner. By `hC` at
   `(F₂, D₂)` every regular elliptic `y ∈ GL_n(F₂)` has a partner, so the
   character of `π₂` has the value `β` at every regular elliptic element.
4. *The sign* (§B.1.h). `unitaryDivisionTransferExistence_of_auxiliarySign` uses
   `AuxiliaryEllipticConstantSign` to identify the nonzero constant with the
   Steinberg sign. For the trace-separation wrapper, `hS` gives an irreducible square-integrable `St` of
   `GL_n(F₂)` with value `(-1)^(n-1)` on the regular elliptic set (`n > 0` by
   `pos_of_finrank_eq_sq`). On every test function supported in the regular
   elliptic set, the distribution character of `π₂` equals
   `β (-1)^(n-1)` times that of `St`: both have the local value `β` at each
   point of the support (`eq_of_hasLocalValue_of_support`), because
   `((-1)^(n-1))² = 1`. Elliptic trace separation (`hsep`) for the one-member
   family `St` gives an equivalence `π₂ ≃ St`, so the character value of `π₂`
   at a regular elliptic element is also `(-1)^(n-1)` and `β = (-1)^(n-1)`.
5. *The relation.* For `g ↔ g'` in `GL_n(F) × Dˣ`, step 2 with a fixed regular
   elliptic `y₁ ↔ y₁'` gives `A g · (-1)^(n-1) = χ q₀ g'`, that is,
   `A g = (-1)^(n-1) χ q₀ g'`. The value `χ q₀ g'` of `τ q₀` is also the value
   of `B` (`hasCharacterValue_iff_of_equivariant` along `τ q₀ ≃ B`). With
   `π₁` irreducible, square-integrable (hence essentially square-integrable
   with exponent `0`) and admissible, and `B` irreducible and admissible, this
   is `IsJacquetLanglandsSmoothPair F D n π₁ B`.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres
centrales simples p-adiques*, in J. N. Bernstein, P. Deligne, D. Kazhdan,
M.-F. Vignéras, *Représentations des groupes réductifs sur un corps local*,
Hermann, 1984, registered as `bdkv-1984-representations-local-field`
(printed page = PDF page − 4). In §B.1.f, printed p. 81, orthogonality
and the Schwarz inequality give one term with multiplicity one. In §B.1.h,
printed p. 82, the correspondence of the unit representation with the
Steinberg representation determines the sign. The Lean proof uses the norm
statement at each place, then reads the sign at the auxiliary place.
