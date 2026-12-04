# Prime powers in the positive Iwahori subgroup

`Langlands.BaseChange.CyclicInductionIwahoriContraction` proves
`cyclicInductionIwahoriContraction : CyclicInductionIwahoriContractionStatement`.

## Statement

Let `F` be a `p`-adic field (`PadicField p`) with integer ring `O` and maximal ideal `𝔭`, and
let `g ∈ GL_{r+1}(O)` lie in the positive Iwahori subgroup: `g i j ∈ 𝔭` for `j < i` and
`g i i − 1 ∈ 𝔭` for all `i`. Then the sequence `s ↦ g^(p^s)`, read in `GL_{r+1}(F)` with its
local field topology, tends to the identity.

## Proof

The reduction `A` of `g − 1` modulo `𝔭` is strictly upper triangular. An induction on `k`
shows that the entry `(i, j)` of `A^k` vanishes whenever `j < i + k`, so `A^(r+1) = 0`. The
residue field has characteristic `p`, so `(1 + A)^(p^(r+1)) = 1 + A^(p^(r+1)) = 1` and
`g^(p^(r+1))` lies in the first principal congruence subgroup
`integralPrincipalCongruence r 𝔭`.

If `h` lies in the principal congruence subgroup of level `𝔭^k` with `k ≥ 1`, then `h^p` lies in
that of level `𝔭^(k+1)`. Indeed, modulo `𝔭^(k+1)` the matrix `X = h − 1` satisfies `X² = 0`,
since `2k ≥ k + 1`, so `h^p ≡ 1 + p X`, and `p X ≡ 0` because `p ∈ 𝔭`. By induction,
`g^(p^(r+1+k))` lies in the congruence subgroup of level `𝔭^(k+1)`.

The principal congruence subgroups are cofinal among the neighbourhoods of the identity of
`GL_{r+1}(F)` (`principalLevelCofinal`), and they decrease with the level
(`principalLevelSubgroup_antitone`). Hence every neighbourhood of the identity contains
`g^(p^s)` for all large `s`.

## Source

This is the convergence `lim_{s→∞} η^(p^s) = 1` at the start of the proof of Waldspurger, *Sur
les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, Canad. J.
Math. 43 (1991), Lemme VI.3, printed pp. 883–884, for an element `η` of the first congruence
subgroup of the Iwahori subgroup.

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
