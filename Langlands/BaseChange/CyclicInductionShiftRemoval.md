# Removing a topologically unipotent factor from a lattice-chain shift

`Langlands.BaseChange.CyclicInductionShiftRemoval` proves
`cyclicInductionShiftRemoval : CyclicInductionShiftRemovalStatement`.

## Statement

Let `F` be a `p`-adic field with integer ring `O`, `V = F^(r+1)`, and `L` an `O`-lattice chain
in `V` (`LatticeChain`). For an `F`-linear automorphism `g` of `V` and `d ∈ ℤ`,
`CriticalDerived.Shifts L d g` says that `g` and `g⁻¹` lie in the filtration steps `d` and
`−d` of the chain order, that is, `g` carries each lattice `L_i` onto `L_(i+d)`.

Let `δ` be an `F`-linear automorphism of `V`, and `u ∈ GL_{r+1}(O)` an element of the positive
Iwahori subgroup (strictly lower entries in the maximal ideal, diagonal entries congruent to one),
acting on `V` as `g`. If `δ` and `g` commute and `δ g` shifts `L` by `d`, then for all
sufficiently large `s` the power `δ^(p^s)` shifts `L` by `p^s d`.

## Proof

By `cyclicInductionIwahoriContraction`, the powers `u^(p^s)` tend to the identity. The unit
subgroup `unitSubgroup F L 0` of the chain order is an open subgroup of `GL_{r+1}(F)`
(`isOpen_unitSubgroup`), so it contains `u^(p^s)` for all large `s`, and such a power shifts `L`
by `0`. Since `δ` and `g` commute, `(δ g)^(p^s) = δ^(p^s) g^(p^s)`, which shifts `L` by
`p^s d`. Multiplying by the inverse of `g^(p^s)`, which shifts by `0`, gives the shift
`p^s d` of `δ^(p^s)`.

## Source

This is the passage from `γ = δη` to the powers of `δ` in the proof of Waldspurger, *Sur les
intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, Canad. J.
Math. 43 (1991), Lemme VI.3, printed pp. 883–884, where `η` lies in the first congruence
subgroup of the Iwahori subgroup and commutes with `δ`.

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
