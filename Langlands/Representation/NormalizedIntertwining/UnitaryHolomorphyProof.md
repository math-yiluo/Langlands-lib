# Holomorphy and nonvanishing for unitary blocks

`unitaryHolomorphy` proves `UnitaryHolomorphyStatement`, Mœglin–Waldspurger (1989),
Proposition I.10, printed p. 639: if the blocks `π_j` are irreducible unitary products of
Tadić building blocks whose complementary exponents `α` satisfy `ε ≤ 1 - 2α` (with `ε ≤ 1`),
then `N(σ, π, ·)` is holomorphic and nonzero at every `s` with `Re(s_i - s_j) > -ε` for
`i < j`.

The proof applies `unitaryHolomorphy_of_spehBlock_refinement` (module
`UnitaryHolomorphyReduction`) to two Library theorems:

- `spehBlockHolomorphy`, the proof of `SpehBlockHolomorphyStatement`, which is the case where
  every block is a Speh representation;
- `refinementHolomorphy`, the proof of `RefinementHolomorphyStatement`, which compares the
  normalized operator of the blocks with the normalized operators of a block refinement.

The reduction writes every Tadić building block of the unitary data as a product of twisted
Speh representations (a complementary induction contributes two Speh blocks with exponents
`±α`). The refinement step reduces the claim to the normalized operators of the refined Speh
blocks at the parameter `s''` shifted by these exponents, which satisfies
`Re(s''_k - s''_l) > -1` for `k < l`, and the Speh case gives holomorphy and nonvanishing there. This is
Mœglin–Waldspurger's argument on p. 639.

## References

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm.
  Sup. (4) 22 (1989), 605–674, proof of Proposition I.10, p. 639.
