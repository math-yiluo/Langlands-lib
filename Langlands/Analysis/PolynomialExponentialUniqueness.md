# Uniqueness of polynomial exponential presentations

Module `Langlands.Analysis.PolynomialExponentialUniqueness`. It imports
`Langlands.Analysis.PolynomialExponentialLimitLoose`, and through it the class
`Langlands.Analysis.IsPolyExpWithin` of `Langlands.Analysis.PolynomialExponentialLimitStatement` and
the one-variable results of `Langlands.Analysis.PolynomialExponentialLimitOneDim`. Throughout, `V`
is a real vector space without topology. `polynomialFunctions V M` is the complex span of products
of at most `M` real-linear forms (`Langlands.Global.polynomialFunctions`).

## Role and origin

Lapid (2011, §4, printed pp. 314–316) works with the class `PE_{≤ l}(A)` of functions
`∑ᵢ Pᵢ(v) e^{⟨λᵢ, v⟩}` with exponents `λᵢ ∈ A` and `∑ᵢ (deg Pᵢ + 1) ≤ l`. In Lean this is
`IsPolyExpWithin A l f`. It asks for some presentation of `f` with these bounds, so a priori the
exponent set depends on the presentation chosen. This module proves the classical fact behind the
usual bookkeeping of exponents: the functions `v ↦ R(v) e^{κ(v)}` with distinct exponents `κ` are
linearly independent. The exponents that actually occur in `f` are therefore intrinsic to `f`. The
module records the consequences used when exponent sets are refined: reduced presentations, the
intersection property, and a counting bound for sums over a finite type.

## Results

- `PolyExpLimit.eq_zero_of_sum_eq_zero` (**linear independence**): let `K` be a finite set of
  real-linear maps `V → ℂ` and let `R_κ ∈ polynomialFunctions V M` for `κ ∈ K`. If
  `∑_{κ ∈ K} R_κ(v) e^{κ(v)} = 0` for every `v ∈ V`, then every `R_κ`, `κ ∈ K`, vanishes
  identically.
- `IsPolyExpWithin.exists_reduced` (**reduced presentations**): if `f ∈ PE_{≤ l}(A)`, then
  `f = ∑_{κ ∈ K} R_κ e^{κ}` over a finite set `K ⊆ A`, with `R_κ ∈ polynomialFunctions V (D_κ)`,
  `∑_{κ ∈ K} (D_κ + 1) ≤ l`, and no `R_κ` identically zero.
- `IsPolyExpWithin.mem_of_reduced` (**the exponents are intrinsic**): if
  `f = ∑_{κ ∈ K} R_κ e^{κ}` with polynomial functions `R_κ` of a common degree bound, none
  identically zero, and `f ∈ PE_{≤ l'}(B)` for some `l'`, then `K ⊆ B`.
- `IsPolyExpWithin.iInter` (**intersections**): if `f ∈ PE_{≤ l}(A_i)` for every index `i` of a
  nonempty index type, then `f ∈ PE_{≤ l}(⋂ᵢ A_i)`.
- `isPolyExpWithin_of_fintype_sum`: for a finite type `σ`, exponents `κ_s` and polynomial
  functions `Q_s` of degree at most `d`, the function `∑_{s ∈ σ} Q_s e^{κ_s}` lies in
  `PE_{≤ |σ| (d + 1)}` of the set `{κ_s : s ∈ σ}`. Several `s` may share an exponent.

## Proofs

**Linear independence.** `PolyExpLimit.exists_separating` gives a vector `w` at which distinct
members of `K` take distinct values. Fix `x ∈ V`. Restricted to the line `x + t w`, each `R_κ` is a
complex polynomial `q_κ` in `t` (`PolyExpLimit.exists_line_poly`), and

  `∑_{κ ∈ K} e^{κ(x)} q_κ(t) e^{κ(w) t} = 0` for all real `t`.

The numbers `κ(w)` are distinct. So the one-variable linear independence of the functions
`tᵏ e^{c t}` (`PolyExpLimit.ev_eq_zero_of_forall`) makes every polynomial `e^{κ(x)} q_κ` zero.
Since `e^{κ(x)} ≠ 0`, `q_κ = 0`, and `R_κ(x) = q_κ(0) = 0`.

**Reduced presentations.** Start from a presentation `f = ∑_{k < m} P_k e^{λ_k}` witnessing
`f ∈ PE_{≤ l}(A)`, with `deg P_k ≤ d_k`. Group the terms by exponent. For each value `κ` of `λ` let
`R_κ` be the sum of the `P_k` with `λ_k = κ`, and let `D_κ` be the largest `d_k` among them. Then
`D_κ + 1` is at most the sum of the `d_k + 1` over the fibre, so `∑_κ (D_κ + 1) ≤ l`. Finally drop
the exponents whose `R_κ` vanishes identically; this keeps the identity and the bound.

**The exponents are intrinsic.** Take a presentation `f = ∑_{k < m} P_k e^{λ_k}` with all
`λ_k ∈ B`. Over the finite set `K' = {λ_k} ∪ K`, put `R'_κ = [κ ∈ K] R_κ − ∑_{λ_k = κ} P_k`. Then
`∑_{κ ∈ K'} R'_κ e^{κ} = f − f = 0`, and all `R'_κ` have a common degree bound. Linear independence
gives `R'_κ = 0`. If some `κ ∈ K` were not in `B`, no `λ_k` would equal `κ`, so `R_κ = R'_κ = 0`,
which contradicts the choice of `K`.

**Intersections.** Take a reduced presentation of `f` from one index (`exists_reduced`). By
`mem_of_reduced`, applied to each `A_i`, its exponents lie in every `A_i`.
`PolyExpLimit.isPolyExpWithin_of_finset` turns it back into membership in `PE_{≤ l}(⋂ᵢ A_i)`.

**Sums over a finite type.** Enumerate `σ` by `Fin |σ|` (`Fintype.equivFin`). The resulting
presentation has `|σ|` terms, each of degree at most `d`.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), §4, printed pp. 314–316, for polynomial
exponential functions and the class `PE^V_{≤ l}(A)`. The linear independence of polynomial
exponentials is classical. The proof here reduces it to one variable along a separating line.
