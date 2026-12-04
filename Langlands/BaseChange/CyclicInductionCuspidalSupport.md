# Lattice-chain support for a tame cuspidal scalar

`Langlands.BaseChange.CyclicInductionCuspidalSupport` proves
`cyclicInductionCuspidalSupport : CyclicInductionCuspidalSupportStatement`.

## Statement

Let `F` be a `p`-adic field (`PadicField p`) with integer ring `O`, `V = F^(r+1)`, `E` a finite
extension field of `F` acting `F`-linearly on `V`, with integer ring `S`, and `L` an `O`-lattice
chain in `V`. Write `B x` for multiplication by `x ∈ E^×` on `V`. Take `π`, `ϖ`, `β`, `e`, `ν`,
`b`, `c` and `a` with the hypotheses of `CyclicInductionTameLatticeNormalizationStatement`:
`β = b ϖ^ν`, `π = c ϖ^e`, `β^e π^(−ν) = a` with `a` a unit whose residue class generates the
residue field of `S` over `O`, and `gcd(ν, e) = 1`. Assume moreover that `p` does not divide `e`.

Let `g ∈ GL_{r+1}(O)` lie in the positive Iwahori subgroup (strictly lower entries in the maximal
ideal, diagonal entries congruent to one), acting on `V` as `g₀`. If `B β` commutes with `g₀`,
`B β · g₀` shifts `L` by `d`, and `d e = L.period · ν`, then `B x` stabilizes `L` for every
`x ∈ E^×`.

## Proof

By `cyclicInductionShiftRemoval`, there is `s` such that `B β^(p^s)` shifts `L` by `p^s d`. Put
`P = p^s`. The scalar `β^P = b^P ϖ^(P ν)` has order `P ν`, and `gcd(P ν, e) = 1` because `p` does
not divide `e`. Its order-zero unit is `(β^P)^e π^(−P ν) = a^P`. The residue field of `S` is
finite of characteristic `p`, so `a^P` and `a` generate the same subalgebra
(`adjoin_prime_power_eq_adjoin`), and the residue class of `a^P` generates the residue field.
The relation `(P d) e = L.period · (P ν)` holds. `cyclicInductionTameLatticeNormalization`,
applied to `β^P`, gives the conclusion.

## Source

This is the field-stability part of the proof of Waldspurger, *Sur les intégrales orbitales
tordues pour les groupes linéaires : un lemme fondamental*, Canad. J. Math. 43 (1991),
Lemme VI.3, printed pp. 883–885 (a version of Kazhdan's lemma). There `γ = δ η` with `δ`
`F'/F`-cuspidal, `η` in the first congruence subgroup of the Iwahori subgroup of `GL(n', F')`,
and `p` prime to `e`. The lemma here takes the shifting product `B β · g₀` with `g₀` in the
positive Iwahori subgroup of `GL_{r+1}(O)`, and concludes the step (1) of that proof: every
lattice of the chain is stable under the integers of `E`. The rest of Lemme VI.3, the
conjugation of `g` into `i_ψ(G') I_{α^e}`, is not proved here.

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
