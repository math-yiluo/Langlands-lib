# Field normalization of a lattice chain from a cuspidal shift

`Langlands.BaseChange.CyclicInductionTameLatticeNormalization` proves
`cyclicInductionTameLatticeNormalization : CyclicInductionTameLatticeNormalizationStatement`.

## Statement

Let `F` be a nonarchimedean local field with integer ring `𝒪_F`, `E` a finite extension field
of `F` with integer ring `S = subfieldIntegers F E`, and `V` an `E`-vector space, viewed over
`F`. Let `L` be an `𝒪_F`-lattice chain in `V` with period `L.period`. For `x ∈ E^×` write `B x`
for multiplication by `x` on `V` (`subfieldUnits F E V`). Assume:

- `π` is a uniformizer of `𝒪_F` and `ϖ` a uniformizer of `S`;
- `β = b ϖ^ν` and `π = c ϖ^e` in `E`, with `b, c ∈ S^×`, `ν ∈ ℤ` and `e ∈ ℕ`;
- `β^e π^(−ν) = a` with `a ∈ S^×`, and the residue class of `a` generates the residue field of
  `S` as an `𝒪_F`-algebra;
- `gcd(ν, e) = 1`;
- `B β` shifts `L` by `d` (`CriticalDerived.Shifts L d (B β)`), and `d e = L.period · ν`.

Then `B x` stabilizes the chain `L`, permuting its lattices, for every `x ∈ E^×`.

## Proof

Multiplication by `π` shifts `L` by one period (`uniformizerStabilizer_shift`). Bézout's
identity gives `i, j` with `ν i + e j = 1`. Then `β^i π^j = b^i c^j ϖ` is a uniformizer `ϖ'` of
`S`, and it shifts `L` by `t = i d + j · L.period`. The relation `d e = L.period · ν` gives
`t e = L.period`, so `t ≥ 0`. Likewise `a = β^e π^(−ν)` shifts `L` by `e d − ν L.period = 0`.
So `ϖ'` and `a` act through the order of the chain. By
`adjoin_uniformizer_residue_generator_eq_top` they generate `S` over `𝒪_F`, so every element of
`S` acts through the order. Every unit of `S` then shifts `L` by `0`. Every `x ∈ E^×` is a unit
of `S` times a power of `ϖ'` (`subfieldUnit_factorization`), hence a product of elements that
shift `L`, so `B x` stabilizes `L`.

## Source

This proves step (1) of the proof of
Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), Lemme VI.3, printed pp. 883–885: every lattice of the
translated chain is stable under the integers of `F'`. Here it is proved for a scalar `δ = β`
that is `F'/F`-cuspidal in the sense of VI.2 (printed p. 883) and already acts on the chain by a
shift. The order and residue hypotheses above are that cuspidality, written with `ν = v_{F'}(β)`,
the ramification index `e` and `a = β^e π^(−ν)`.

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
