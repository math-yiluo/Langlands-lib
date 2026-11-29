# Prime-power indices, degree and determinant exponent of the Heisenberg representation

This module collects the elementary arithmetic used when a representation of `J¹(β, 𝔄)` is
extended across a subgroup of index prime to the residue characteristic `p` of `F`. It shows that
the index `[K : H ∩ K]` is a power of `p` when `K ≤ U¹(𝔄)` and `H` contains a unit group
`U^j(𝔄)`, `j ≥ 1`. It deduces that a representation `η` of `J¹(β, 𝔄)` that acts on `H¹(β, 𝔄)`
by the scalars of a simple character, with `(dim η)² = [J¹ : H¹]`, has `p`-power dimension and
that the determinant of every `η(j)` has `p`-power order.

## Results

- `unitFiltration_succ_relIndex_eq_pow L i hi`: for `i ≥ 1`, the index `[U^i(𝔄) : U^{i+1}(𝔄)]`
  is a power of `p`.
- `unitFiltration_relIndex_one_eq_pow L j`: the index `[U^1(𝔄) : U^{j+1}(𝔄)]` is a power of `p`.
- `relIndex_eq_pow_of_unitFiltration_le L hK hj hdeep`: if `K ≤ U^1(𝔄)` and a subgroup `H`
  contains `U^j(𝔄)` for some `j ≥ 1`, then `H.relIndex K`, the index `[K : H ∩ K]`, is a power of
  `p`.
- `heisenberg_finrank_det_eq_pow L n β tail hψ hθ η hscalar hdim`: let `ψ` be an additive
  character with `IsBKAdditiveCharacter ψ`, let `θ ∈ C(𝔄, 0, β)` be a simple character for `ψ`
  on `H¹ = H¹(β, 𝔄)` and `η` a representation of `J¹ = J¹(β, 𝔄)` on a complex
  vector space `W` that acts on `H¹` by the scalars `θ(h)` and satisfies
  `(dim W)² = [J¹ : H¹]`. Then `dim W = p^d` for some `d`, and there is `e` with
  `det η(j)^(p^e) = 1` for every `j ∈ J¹`.

## Proofs

For the successive quotient, the Library map `LatticeChain.unitFiltrationToQuotient` sends
`x ∈ U^i(𝔄)` to the class of `x - 1` in `𝔓^i/𝔓^{i+1}`. For `i ≥ 1` it is a surjective
homomorphism whose kernel is `U^{i+1}(𝔄)`. Multiplying by the maximal ideal of `𝒪_F` moves the
filtration down a full period of the lattice chain, so the maximal ideal kills `𝔓^i/𝔓^{i+1}`. That
quotient is therefore a finite-dimensional vector space over the residue field, and its cardinality
is a power of `p`. Multiplicativity of the relative index (`Subgroup.relIndex_mul_relIndex`) and
induction on `j` give the index `[U^1 : U^{j+1}]`.

For `relIndex_eq_pow_of_unitFiltration_le`, the group `U^1(𝔄)` normalizes `U^j(𝔄)` (the
Library's normalizer results for the unit filtration). So the index of `U^j(𝔄)` in `K` divides
its index in `U^1(𝔄)` (`Subgroup.relIndex_dvd_index_of_normal`). Since `U^j(𝔄) ≤ H`, the index
`[K : H ∩ K]` divides this as well. A divisor of a power of the prime `p` is a power of `p`.

For the Heisenberg representation, `simpleCharacter_trivial_on_deep_units` provides `k ≥ 1` with
`U^k(𝔄) ≤ H¹` and `θ` trivial on `U^k(𝔄)`. Since `J¹ ≤ U^1(𝔄)`, the index `[J¹ : H¹]` is a power
of `p`. It equals `(dim W)²`, so `dim W` divides a power of `p` and is a power of `p`. The scalar
action makes `η` trivial on `U^k(𝔄)`, so the kernel of `η` contains `U^k(𝔄)` and has `p`-power
index `p^e` in `J¹`. Then `j^(p^e)` lies in the kernel for every `j ∈ J¹`, and
`det η(j)^(p^e) = det η(j^(p^e)) = 1`.

## Relation to the literature

Bushnell–Kutzko (1993), §1.1, printed p. 22, give the canonical isomorphism
`U^{r+1}(𝔄)/U^{n+1}(𝔄) ≅ 𝔓^{r+1}/𝔓^{n+1}`, `x ↦ x - 1`, for integers with
`n > r ≥ ⌊n/2⌋ ≥ 0`. The first result uses only the successive-depth case `r = i - 1`, `n = i`
with `i ≥ 1`, which lies in this range: there it is the isomorphism
`U^i(𝔄)/U^{i+1}(𝔄) ≅ 𝔓^i/𝔓^{i+1}`. The Library map `unitFiltrationToQuotient`,
`U^i(𝔄) → 𝔓^i/𝔓^j`, takes the bound `j ≤ i + i`, which for `i = r + 1`, `j = n + 1` is the
condition `r ≥ ⌊n/2⌋`. The Lean proof uses it with `j = i + 1` and the bound `i + 1 ≤ i + i`,
which holds because `i ≥ 1`. The identity
`(dim η)² = [J¹ : H¹]` is part of Proposition (5.1.1), printed p. 158. The book uses the
consequences above without separate statements; the module states and proves them for the Lean
definitions of the Library.
