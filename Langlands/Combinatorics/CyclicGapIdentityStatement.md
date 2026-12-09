# An alternating sum over the subsets of a cycle

This module states an identity of rational functions in one real variable and does not prove
it. It is the identity for `E_m(Q)` in block (iii) of the note
`notes/harmonic-analysis/inner-form-identity-germ-euler-poincare.md`, written without the
factor `(Q - 1)^m`.

## Definitions

- `Langlands.Combinatorics.cyclicGap m t s` is `sInf {k : ℕ | 0 < k ∧ (s + k) % m ∈ t}`. For
  `m > 0`, `t ⊆ {0, …, m-1}` and `s ∈ t` the set contains `m`, so the value is the distance
  from `s` to the next element of `t` going around the cycle `ℤ/m`, and lies in `[1, m]`; it
  is `m` exactly when `t = {s}`. The gaps of the elements of a nonempty `t` add up to `m`.
- `Langlands.Combinatorics.unnormalizedQFactorial Q g` is `∏_{k=1}^{g} (Q^k - 1)`, that is
  `(Q - 1)^g [g]_Q!` with `[g]_Q!` the `Q`-factorial; its value at `g = 0` is `1`.

## Statement

`Langlands.Combinatorics.CyclicGapIdentityStatement` says: for every natural number `m > 0`
and real `Q > 1`,

  `∑_{∅ ≠ t ⊆ {0, …, m-1}} (-1)^(|t| - 1) ∏_{s ∈ t} (∏_{k=1}^{gap_t(s)} (Q^k - 1))⁻¹
     = (-1)^(m - 1) / (Q^m - 1)`.

Natural-number subtraction in the exponents is harmless: `|t| ≥ 1` and `m ≥ 1`.

Since the gaps of `t` add up to `m`, multiplying both sides by `(Q - 1)^m` gives the form used
in the note: `E_m(Q) = ∑_t (-1)^(|t|-1) / ∏_i [m_i]_Q! = (-1)^(m-1) (Q - 1)^m / (Q^m - 1)`,
where `(m_i)` are the cyclic gaps of `t`. In the note, `[P_t : I] = ∏_i [m_i]_Q!` is the index
of the standard Iwahori subgroup in the parahoric subgroup of a facet `t` of the standard
chamber of `GL_m(D)`, with `Q` the order of the residue field of `D`, and `E_m(Q)` enters the
value at `0` of an Euler–Poincaré function on `M_m(D)`.

For `m = 1` both sides are `1 / (Q - 1)`. For `m = 2` the left side is
`2 / ((Q - 1)(Q^2 - 1)) - 1 / (Q - 1)^2 = -1 / (Q^2 - 1)`. The identity was also checked in
exact rational arithmetic for `m ≤ 6` and `Q ∈ {2, 3, 7/2}`.

## Proof sketch

Write `w(g) = 1 / ∏_{k=1}^{g} (Q^k - 1)` and `p = Q⁻¹ ∈ (0, 1)`. Classify a nonempty `t` by
the gap containing the vertex `0` (its length `j` and the position of `0` in it, `j`
choices) and the linear composition of `m - j` formed by the other gaps. This gives

  `LHS = ∑_{j=1}^{m} j w(j) S_{m-j}`, where `S_k = ∑ (-1)^ℓ w(c_1) ⋯ w(c_ℓ)`

over the compositions `(c_1, …, c_ℓ)` of `k` (`S_0 = 1`). In terms of power series in `z`,
`∑_k S_k z^k = 1 / (1 + W(z))` with `W(z) = ∑_{g ≥ 1} w(g) z^g`, so the left side is the
coefficient of `z^m` in `z W'(z) / (1 + W(z))`. Since `∏_{k=1}^{g} (Q^k - 1) = Q^{g(g+1)/2}
∏_{k=1}^{g} (1 - p^k)`, Euler's identity gives `1 + W(z) = ∏_{k ≥ 1} (1 + z p^k)`, hence
`z W'(z) / (1 + W(z)) = ∑_{k ≥ 1} z p^k / (1 + z p^k)`, whose coefficient of `z^m` is
`(-1)^(m-1) p^m / (1 - p^m) = (-1)^(m-1) / (Q^m - 1)`. Equivalently,
`S_k = (-1)^k Q^{k(k-1)/2} / ∏_{i=1}^{k} (Q^i - 1)`, and the identity can be reduced to the
finite `Q`-binomial theorem.

The Lean declaration is a `Prop`-valued `def`; the module introduces no axiom or theorem.
