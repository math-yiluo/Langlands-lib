# Comparison in the shifted zeta parameter

The global functional equation of Godement and Jacquet, *Zeta Functions
of Simple Algebras*, LNM 260 (1972), Theorem 13.8, printed p. 179,
relates the zeta integral at `u` to the dual integral at `n - u`. The
local zeta quotients of the Library use the shifted parameter
`s = u - (n - 1)/2` (`simpleZetaShift n`), in which this reflection
becomes `s ↦ 1 - s`. This module translates a comparison of two global
equations into the shifted parameter.

## Results

`divisionZetaShiftedComparison` takes a finite index set `S`, integers
`q i > 1`, and meromorphic functions `Z`, `Zd`, `Z₁`, `Zd₁` with
`Z(u) = Zd(n - u)` and `Z₁(u) = Zd₁(n - u)` as meromorphic germs
(`MeromorphicEq`). It assumes that `Z` has a point where it is analytic
and nonzero. It also takes local functions `I i`, `Id i`, `I₁ i`, `Id₁ i`
with rational continuations `R i`, `Rd i`, `R₁ i`, `Rd₁ i` in
`q_i^{-s}` (`HasRationalContinuation`), where `R i ≠ 0` and `R₁ i ≠ 0`.
Suppose that, for all `s` in some right half-plane,

- `Z(s + (n - 1)/2) = E(s) ∏_{i ∈ S} I i (s)` and
  `Z₁(s + (n - 1)/2) = E(s) ∏_{i ∈ S} I₁ i (s)`;
- `Zd(s + (n - 1)/2) = Ed(s) ∏_{i ∈ S} Id i (s)` and
  `Zd₁(s + (n - 1)/2) = Ed(s) ∏_{i ∈ S} Id₁ i (s)`,

with the same functions `E` and `Ed` in both lines. Then, for all
sufficiently large real `t`,

`∏_{i ∈ S} Rd i (q_i^{-(1-t)}) / R i (q_i^{-t}) = ∏_{i ∈ S} Rd₁ i (q_i^{-(1-t)}) / R₁ i (q_i^{-t})`.

## Proof

A private lemma translates the germ equality: `Z(u) = Zd(n - u)` gives
`Z(s + δ) = Zd((1 - s) + δ)` with `δ = (n - 1)/2`, since
`n - (s + δ) = (1 - s) + δ`. Each rational continuation agrees with its
local function on a right half-plane. Because `S` is finite, a second
private lemma gives, for each of the four families `I`, `Id`, `I₁`,
`Id₁`, a cutoff `a`, `b`, `c`, `e` such that the finite product of the
local functions equals the product of the evaluated rational functions
for `Re s` beyond that cutoff. Let `σ₀` be the maximum of these four
cutoffs and the cutoff `σ` of the global factorizations. On the common
right half-plane `Re s > σ₀` all four product identities and both
factorizations hold at once. There `zetaHalfPlaneComparison`, applied to
the translated functions with unit scalars, cancels the common factors
`E` and `Ed` and gives the stated equality.
