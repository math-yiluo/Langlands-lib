# The split component acts on induced representations by a character

Module `Langlands.Representation.RealReductive.InducedSplitCentralAction`.

Let `R` be a linear real reductive group of inner type, `P` a parabolic pair of `R` with split
part `𝔞`, `σ` a Hilbert representation of `M = P.zeroLeviSubgroup` and `ν ∈ 𝔞*_ℂ`. The split
component `𝔰 = 𝔭 ∩ 𝔷(𝔤)` (`RealReductiveGroup.lieSplitComponent`) lies in `𝔞`, through
`ParabolicPair.centralSplitInclusion`. This module shows that `exp H`, `H ∈ 𝔰`, acts on the
normalized induced representation `Ind_{MAN}^G(σ ⊗ e^ν ⊗ 1)` by the scalar `e^{ν(H)}`.

This is the familiar fact that the central split torus `A_G` acts on `Ind(σ ⊗ e^ν)` through the
character `e^ν` restricted to `𝔞_G` (Knapp 1986, *Representation Theory of Semisimple Groups*,
Ch. VII, §1, with `A_G` central). The module proves it from the Library's definitions.

## Results

- `ParabolicPair.coe_centralSplitInclusion`: `centralSplitInclusion` does not change the
  underlying element of the ambient algebra.
- `ParabolicPair.IsRoot.apply_centralSplitInclusion`: every restricted root `α` of `𝔞` vanishes
  on `𝔰`. A root space `𝔤_α` contains a nonzero `Y` with `H Y - Y H = α(H) Y`. An element `H`
  of `𝔰` commutes with every element of the Lie algebra (`commute_of_mem_lieSplitComponent`),
  so `α(H) Y = 0` and `α(H) = 0`.
- `ParabolicPair.rho_centralSplitInclusion`: the half-sum `ρ = ½ ∑_{α>0} (dim 𝔤_α) α`
  (`ParabolicPair.rho`) vanishes on `𝔰`. The proof is induction over the finite sum
  (`finsum_mem_induction`), using the previous item for each positive root.
- `ParabolicPair.normalizedInductionTranslation_exp_lieSplitComponent`: on the smooth vectors
  `F` of the induced picture, `exp H` acts by `e^{ν(H)}`. Since `A_G` is central
  (`RealReductiveGroup.splitComponent_le_center`, inner type), `F((exp H)⁻¹ x) = F(x exp(-H))`.
  At the identity covering, `exp(-H)` is `coverA (-H)` (`ParabolicPair.coverA_id`). The
  covariance of `inducedSmooth`, with `m = 1` and `n = 1`, gives
  `F(x exp(-H)) = e^{-(ν(-H) + ρ(-H))} F(x) = e^{ν(H)} F(x)`.
- `ParabolicPair.normalizedInductionRep_exp_lieSplitComponent`: the same holds on the whole
  Hilbert space `normalizedInductionSpace`. The two bounded operators agree on the dense image
  of the smooth vectors (`ext_of_normalizedInductionEmbed`, `normalizedInductionRep_embed`).
- `ParabolicPair.centralCharacter_exp_lieSplitComponent`: if the induced representation has a
  central character `ωZ` (`HasCentralCharacter`) and a nonzero vector, then
  `ωZ(exp H) = e^{ν(H)}` for every `H ∈ 𝔰`. The proof compares the two scalars on a nonzero
  vector.
