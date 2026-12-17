# Neighboring block signs for a highly non-tempered summand

This module states and proves Lemma 7.1.3 of H. Atobe, W. T. Gan, A. Ichino, T. Kaletha,
A. Mínguez and S. W. Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3 (statement pp. 120–121, proof pp. 121–122), in good parity. The
representation theory enters through explicit inputs: Theorem C.4.3 (p. 174) with Proposition
C.4.1 (p. 172), Lemma 7.1.2 (p. 120) with Corollary 4.4.5 (p. 91), and the Jacquet module
occurrences in the proof of Lemma 7.1.3. The module derives the three sign formulas from these
inputs. It does not assume them.

Page numbers are those printed in the arXiv v3 PDF.

## Blocks

A good-parity tempered L-parameter is recorded as a `Multiset (W × ℕ)`. A pair `(c, e)` is a block
`ρ ⊠ S_e`, where `c : W` is the class of the irreducible representation `ρ` of the Weil group
(for example an element of `IrreducibleBasis (weilSubgroup F E)`). The multiplicity of the block is
the multiplicity of the pair. `ofFamily ρ a` is the multiset of a finite family of blocks
`ρ_i ⊠ S_{a_i}`.

`lowerBlocks b d φ` is the parameter
`φ − (ρ ⊠ S_d)^{⊕k} ⊕ (ρ ⊠ S_{d−2})^{⊕k}` of Proposition C.4.1, where `ρ` has class `b` and `k` is
the multiplicity of `(b, d)` in `φ`. For `d = 2` the `k` blocks are deleted.

## Tempered derivatives (Theorem C.4.3)

A `DerivativeSystem W` has the following data:

- a type `Rep` of irreducible tempered representations of good parity;
- their parameters `param`;
- the values `gen σ c e = ⟨e(c, e, 1), σ⟩_φ` of their characters at the generators;
- partial maps `deriv b d`.

For `d = 2x + 1`, `deriv b d σ` is the highest derivative `D^{(k)}_{ρ|·|^x}(σ)` at the full
multiplicity `k` of `ρ ⊠ S_d` in the parameter of `σ`, with `none` standing for zero.

`DerivativeSystem.Criterion` states Theorem C.4.3 at this multiplicity for blocks with `d ≥ 2`
(that is `x > 0`), together with Proposition C.4.1 for the nonzero derivative. Its fields are:

- `gen_sq`: the generator values are `±1`.
- `deriv_eq_none_iff`: the derivative vanishes exactly in two cases. Either `d ≥ 3`, the block
  `ρ ⊠ S_{d−2}` is present and `⟨e(ρ, d, 1), σ⟩ ≠ ⟨e(ρ, d−2, 1), σ⟩`. Or `d = 2` and
  `⟨e(ρ, 2, 1), σ⟩ = −1`.
- `param_deriv`: the parameter of a nonzero derivative is `lowerBlocks b d (param σ)`.
- `gen_deriv_lowered`, `gen_deriv_other`: the character of the derivative takes the value of the
  generator of length `d` at the generator of length `d − 2`. It is unchanged at the other blocks.

`chain b d l σ` applies `l` successive highest derivatives over `b`, at the lengths
`d, d − 2, …, d − 2l + 2`, that is at the exponents `x, x − 1, …, x − l + 1`. A nonzero chain
from a block of multiplicity `k` with no block over `b` at the intermediate lengths is the
occurrence of `(ρ|·|^x)^k × ⋯ × (ρ|·|^{x−l+1})^k ⊗ (nonzero)` in a Jacquet module of `σ`.
Each step moves all `k` copies of the block down by two, so the multiplicity stays `k`.

`DerivativeSystem.chain_ne_none_iff` is proved by induction on `l` from `Criterion`. Suppose
`1 ≤ l`, `2l ≤ d`, the block `(b, d)` is present, and no block over `b` has a length strictly between
`d − 2l` and `d` of the same parity. Then the chain is nonzero exactly when `ChainTest` holds:

- if `d = 2l`, the value at `(b, d)` is not `−1`;
- if `d > 2l` and the block `(b, d − 2l)` is present, the values at `(b, d)` and `(b, d − 2l)`
  agree.

In the induction step, the first derivative is nonzero because the block of length `d − 2` is
absent. Proposition C.4.1 then moves the value at `(b, d)` to `(b, d − 2)` and keeps the other
values.

## The correction of Lemma 7.1.2

`correction φ c d` is `1` for even `d`. For odd `d` it is `−(−1)^m`, where `m = baseCount φ c` is
the number of blocks of `φ` over `c` of any length, counted with multiplicity. This is the ratio
`⟨e(ρ, 1, d), π⟩_ψ / ⟨e(ρ, d, 1), σ⟩_φ` of Lemma 7.1.2, computed in Corollary 4.4.5.

`overlapCharacter_eq_correction` identifies `correction (ofFamily ρ a) (ρ i) (a i)` with the value
of the co-tempered overlap character `Packet.GoodFamily.overlapCharacter` at the generator of the
block `i`. It does so through `Packet.GoodFamily.overlapCharacter_generator`, under that theorem's
hypotheses. `correction_add_pair` shows that adding the two blocks `ρ_GL ⊠ S_n` of
`φ_GL ⊕ ᶜφ_GL^∨` does not change the correction at a length of the parity of `n`: the count `m`
changes by two.

## Neighbors

`upperNeighbor φ₀ b n` is `d₊ = min {d ≥ n | (b, d) ∈ φ₀}`, and `0` when this set is empty.
`lowerNeighbor φ₀ b n` is `d₋ = max {d < n | (b, d) ∈ φ₀}`, and the formal length `0` when this
set is empty. `formalValue p b d` is `p b d`, with the formal value `1` at `d = 0` as in case (2)
of the lemma. `upperNeighbor_spec` and `lowerNeighbor_spec` give membership, the bound and
extremality.

## The setting

`Setting S` holds the data of Lemma 7.1.3 for `φ_GL = ρ_GL ⊠ S_n`, `n = 2α + 1`, of the same type
as `φ₀`:

- `φ₀`, `b` (the class of `ρ_GL`) and `n > 0`. The blocks of `φ₀` have positive length, and the
  blocks of `φ₀` over `b` have the parity of `n` (`parity`).
- The Aubert dual `σ₀ = π̂₀ ∈ Π_{φ₀}` of `π₀ ∈ Π_{ψ₀}`, with `param₀`. The values
  `p₀ c e = ⟨e(c, 1, e), π₀⟩_{ψ₀}` satisfy Lemma 7.1.2 (`pairing₀`).
- The irreducible summands `π` of `I_P(π_GL ⊠ π₀)` (`Summand`). Each has an Aubert dual
  `σ = π̂ ∈ Π_φ`, `φ = φ₀ + 2 · (ρ_GL ⊠ S_n)` (`dual`, `param`). The values
  `p π c e = ⟨e(c, 1, e), π⟩_ψ` satisfy Lemma 7.1.2 (`pairing`).
- `restrict`: since `σ ⊂ I_P(σ_GL ⊠ σ₀)`, the character of `σ` restricts to that of `σ₀` on the
  blocks of `φ₀` (§1.10, p. 31).
- `separate`: summands with equal generator values coincide, since Aubert duality is injective
  and an element of `Π_φ` is determined by its character.
- `IsHNT`: the highly non-tempered summands of Definition 6.4.1 (p. 109).

In the lemma, `s_u = e(ρ_GL, 1, 2α + 1)` (p. 120), so `⟨s_u, π⟩_ψ` is `T.p π T.b T.n`.

`Setting.Inputs` records the Jacquet module calculations of the proof (pp. 121–122) as
statements about chains of highest derivatives. They come from the standard modules,
[AG, Lemma 2.2], Tadić's formula, Casselman's criterion, [Jantzen, Theorem 2.2.1, Proposition
2.1.4] and the exchange of Jacquet modules under Aubert duality (Lemma C.2.3). The inputs are:

- `upper`: in case (1) with `d₊ > n`, put `x = (d₊ − 1)/2` and let `k` be the multiplicity of
  `ρ_GL ⊠ S_{d₊}`. If `(ρ|·|^x)^k × ⋯ × (ρ|·|^{α+1})^k` occurs in the Jacquet module of `σ₀`,
  then it occurs in that of `σ`. Both are chains of `(d₊ − n)/2` steps from `d₊`.
- `lower`: without an upper neighbor, put `y = (d₋ − 1)/2`. Then
  `(ρ|·|^α)^2 × ⋯ × (ρ|·|^{y+1})^2` occurs in the Jacquet module of `σ`. This is the chain of
  `(n − d₋)/2` steps from `n`. In case (3) the paper sets `d₋ = 1`, and `(n − 1)/2 = (n − 0)/2`
  for odd `n`, so the formal length `0` gives the same number of steps.
- `branch`: in case (3), the two choices of `τ ↪ ρ_GL ⋊ τ₀` in Definition 6.4.1 give two different
  highly non-tempered summands.

## The statement

`NeighborSignStatement` says that, for every `S` with `S.Criterion` and every `T : Setting S`
with `T.Inputs`, the following three cases hold.

1. Suppose `φ₀` contains `ρ_GL ⊠ S_d` with `d ≥ n`. Then every highly non-tempered `π` has
   `⟨s_u, π⟩_ψ = ⟨e(ρ_GL, 1, d₊), π₀⟩_{ψ₀}`.
2. Suppose there is no such block, and `φ₀` contains `ρ_GL ⊠ S_d` with `d < n` or `n` is even.
   Then every highly non-tempered `π` has `⟨s_u, π⟩_ψ = ⟨e(ρ_GL, 1, d₋), π₀⟩_{ψ₀}`, with the
   value `1` at the formal length `d₋ = 0`.
3. Suppose `n` is odd and `φ₀` has no block over `ρ_GL`. Then there are highly non-tempered
   `π₁, π₂` such that every highly non-tempered summand is one of them,
   `⟨s_u, π₁⟩_ψ = 1` and `⟨s_u, π₂⟩_ψ = −1`. In particular there are precisely two.

`neighborSign` proves it from `Setting.upper_sign`, `Setting.lower_sign` and
`Setting.odd_empty`.

## The proof

`Setting.p_eq_of_gen` applies Lemma 7.1.2 to `ψ` at `(b, n)` and to `ψ₀` at `(b, d)`, together
with `correction_add_pair`. This reduces each equality of pairings to the generator equality
`⟨e(ρ, n, 1), σ⟩_φ = ⟨e(ρ, d, 1), σ₀⟩_{φ₀}`.

- Case (1), `d₊ = n`: `restrict` at `(b, n) ∈ φ₀`.
- Case (1), `d₊ > n`: let `l = (d₊ − n)/2`. By minimality of `d₊`, no block of `φ₀` over `b` lies
  in `[n, d₊)`, so `ChainTest` for `σ₀` is vacuous. `chain_ne_none_iff` then shows that the chain
  for `σ₀` is nonzero, and `upper` makes the chain for `σ` nonzero. In `φ` the only block over
  `b` in `[n, d₊)` is `(b, n)` at the end of the chain. So `ChainTest` for `σ` gives
  `⟨e(ρ, d₊, 1), σ⟩ = ⟨e(ρ, n, 1), σ⟩`, and `restrict` at `(b, d₊)` finishes.
- Case (2) with a lower neighbor: let `l = (n − d₋)/2`. Here `d₋ > 0` and `d₋ ≡ n` mod 2. By
  maximality of `d₋` and the absence of an upper neighbor, the chain from `(b, n)` in `φ` has no
  intermediate blocks. `lower` and `ChainTest` give `⟨e(ρ, n, 1), σ⟩ = ⟨e(ρ, d₋, 1), σ⟩`, and
  `restrict` finishes.
- Case (2) with `n` even and no block over `b` below `n`: `d₋ = 0` and `l = n/2`. `ChainTest`
  says the value at `(b, n)` is not `−1`, so it is `1` by `gen_sq`. The correction at even `n` is
  `1`, so `⟨s_u, π⟩_ψ = 1`, the formal value.
- Case (3): `baseCount φ b = 2`, so the correction at `(b, n)` is `−1` and
  `⟨s_u, π⟩_ψ = −⟨e(ρ, n, 1), σ⟩_φ`. Two summands agree on `φ₀` by `restrict`. So by `separate`,
  a summand is determined by its value at `(b, n)`, which lies in `{±1}` by `gen_sq`. The two
  different summands of `branch` therefore take the two values, and every summand is one of
  them.
